package pde

import (
	"fmt"
	"math"
	"noether/internal/dim"
)

// NSScheme selects the time integrator for 2D incompressible Navier-Stokes (ω-ψ).
type NSScheme string

const (
	NSSchemeRK4   NSScheme = "rk4"
	NSSchemeAB2CN NSScheme = "ab2_cn"
)

// NS2DConfig configures the 2D incompressible Navier-Stokes vorticity-streamfunction
// solver on the periodic domain [0, 2π)^2 with N = 2^m grid points per side.
type NS2DConfig struct {
	N      int
	Nu     float64
	Dt     float64
	Steps  int
	Omega0 []float64
	Scheme NSScheme
	Exact  func(x, y, t float64) float64
}

// NS2DResult holds the evolved vorticity and velocity fields plus diagnostics.
type NS2DResult struct {
	Omega            []float64
	U                []float64
	V                []float64
	Psi              []float64
	N                int
	T                float64
	AdvCFL           float64
	DiffCFL          float64
	DissipationErr   float64
	EnergyHistory    []float64
	EnstrophyHistory []float64
	Monitor          Monitor
	Dims             map[string]dim.Vec
}

// NS2DDims returns the SI dimension metadata map for 2D ω-ψ Navier-Stokes.
func NS2DDims() map[string]dim.Vec {
	return map[string]dim.Vec{
		"omega": DimVorticity(),
		"psi":   DimStreamfunc(),
		"u":     DimVelocity(),
		"v":     DimVelocity(),
		"nu":    DimDiffusivity(),
		"x":     dim.BaseSI(dim.L),
		"y":     dim.BaseSI(dim.L),
		"t":     dim.BaseSI(dim.T),
	}
}

// TaylorGreenInit returns the initial vorticity ω(x,y,0) = 2*cos(x)*cos(y) on [0, 2π)^2.
// Its exact solution under 2D incompressible Navier-Stokes is 2*cos(x)*cos(y)*exp(-2*ν*t).
func TaylorGreenInit(n int) []float64 {
	dx := 2.0 * math.Pi / float64(n)
	w := make([]float64, n*n)
	for i := 0; i < n; i++ {
		cx := math.Cos(float64(i) * dx)
		for j := 0; j < n; j++ {
			cy := math.Cos(float64(j) * dx)
			w[i*n+j] = 2.0 * cx * cy
		}
	}
	return w
}

// TaylorGreenExact evaluates the exact Taylor-Green vorticity at (x, y, t) for viscosity nu.
func TaylorGreenExact(x, y, t, nu float64) float64 {
	return 2.0 * math.Cos(x) * math.Cos(y) * math.Exp(-2.0*nu*t)
}

// DoubleShearInit returns a smooth periodic double shear layer vorticity field on [0, 2π)^2
// suitable for vortex roll-up and merging benchmarks.
func DoubleShearInit(n int) []float64 {
	const (
		rho   = math.Pi / 10.0
		delta = 0.05
	)
	dx := 2.0 * math.Pi / float64(n)
	w := make([]float64, n*n)
	for i := 0; i < n; i++ {
		x := float64(i) * dx
		vx := delta * math.Cos(x)
		for j := 0; j < n; j++ {
			y := float64(j) * dx
			var uy float64
			if y <= math.Pi {
				s := (y - 0.5*math.Pi) / rho
				c := math.Cosh(s)
				uy = 1.0 / (rho * c * c)
			} else {
				s := (1.5*math.Pi - y) / rho
				c := math.Cosh(s)
				uy = -1.0 / (rho * c * c)
			}
			w[i*n+j] = vx - uy
		}
	}
	return w
}

type nsWorkspace struct {
	n      int
	nn     int
	k      []float64
	k2     []float64
	invK2  []float64
	deMask []bool

	// Reusable scratch buffers for zero-churn stepping.
	uHat  []complex128
	vHat  []complex128
	wxHat []complex128
	wyHat []complex128
	psiH  []complex128
	adv   []complex128
	u     []float64
	v     []float64
}

func newNSWorkspace(n int) *nsWorkspace {
	nn := n * n
	k := make([]float64, n)
	for i := 0; i < n; i++ {
		if i < n/2 {
			k[i] = float64(i)
		} else if i == n/2 {
			k[i] = 0 // Nyquist mode zeroed for odd spectral derivatives.
		} else {
			k[i] = float64(i - n)
		}
	}

	kCut := float64(n) / 3.0
	k2 := make([]float64, nn)
	invK2 := make([]float64, nn)
	deMask := make([]bool, nn)
	for i := 0; i < n; i++ {
		kx := k[i]
		keepX := math.Abs(kx) < kCut && i != n/2
		for j := 0; j < n; j++ {
			ky := k[j]
			idx := i*n + j
			kk := kx*kx + ky*ky
			k2[idx] = kk
			if kk > 0 {
				invK2[idx] = 1.0 / kk
			}
			keepY := math.Abs(ky) < kCut && j != n/2
			deMask[idx] = keepX && keepY
		}
	}

	return &nsWorkspace{
		n:      n,
		nn:     nn,
		k:      k,
		k2:     k2,
		invK2:  invK2,
		deMask: deMask,
		uHat:   make([]complex128, nn),
		vHat:   make([]complex128, nn),
		wxHat:  make([]complex128, nn),
		wyHat:  make([]complex128, nn),
		psiH:   make([]complex128, nn),
		adv:    make([]complex128, nn),
		u:      make([]float64, nn),
		v:      make([]float64, nn),
	}
}

// poissonSolve computes ψ̂, û, v̂ and physical u, v from ω̂.
// ψ̂_k = ω̂_k / |k|^2 (ψ̂_0 = 0), û_k = i*k_y*ψ̂_k, v̂_k = -i*k_x*ψ̂_k.
func (ws *nsWorkspace) poissonSolve(wHat []complex128) error {
	n := ws.n
	for i := 0; i < n; i++ {
		kx := ws.k[i]
		row := i * n
		for j := 0; j < n; j++ {
			ky := ws.k[j]
			idx := row + j
			psi := wHat[idx] * complex(ws.invK2[idx], 0)
			ws.psiH[idx] = psi
			ws.uHat[idx] = complex(0, ky) * psi
			ws.vHat[idx] = complex(0, -kx) * psi
		}
	}
	if err := fft2D(ws.uHat, n, true); err != nil {
		return err
	}
	if err := fft2D(ws.vHat, n, true); err != nil {
		return err
	}
	for idx := 0; idx < ws.nn; idx++ {
		ws.u[idx] = real(ws.uHat[idx])
		ws.v[idx] = real(ws.vHat[idx])
	}
	return nil
}

// nonlinearHat computes the 2/3-rule dealiased Fourier transform of -u·∇ω.
func (ws *nsWorkspace) nonlinearHat(wHat, dst []complex128) error {
	n := ws.n
	for i := 0; i < n; i++ {
		kx := ws.k[i]
		row := i * n
		for j := 0; j < n; j++ {
			ky := ws.k[j]
			idx := row + j
			if !ws.deMask[idx] {
				ws.uHat[idx] = 0
				ws.vHat[idx] = 0
				ws.wxHat[idx] = 0
				ws.wyHat[idx] = 0
				continue
			}
			w := wHat[idx]
			psi := w * complex(ws.invK2[idx], 0)
			ws.uHat[idx] = complex(0, ky) * psi
			ws.vHat[idx] = complex(0, -kx) * psi
			ws.wxHat[idx] = complex(0, kx) * w
			ws.wyHat[idx] = complex(0, ky) * w
		}
	}
	if err := fft2D(ws.uHat, n, true); err != nil {
		return err
	}
	if err := fft2D(ws.vHat, n, true); err != nil {
		return err
	}
	if err := fft2D(ws.wxHat, n, true); err != nil {
		return err
	}
	if err := fft2D(ws.wyHat, n, true); err != nil {
		return err
	}
	for idx := 0; idx < ws.nn; idx++ {
		u := real(ws.uHat[idx])
		v := real(ws.vHat[idx])
		wx := real(ws.wxHat[idx])
		wy := real(ws.wyHat[idx])
		ws.adv[idx] = complex(-(u*wx + v*wy), 0)
	}
	if err := fft2D(ws.adv, n, false); err != nil {
		return err
	}
	for idx := 0; idx < ws.nn; idx++ {
		if ws.deMask[idx] {
			dst[idx] = ws.adv[idx]
		} else {
			dst[idx] = 0
		}
	}
	return nil
}

// rhsHat computes dω̂/dt = (-u·∇ω)̂ - ν|k|^2 ω̂.
func (ws *nsWorkspace) rhsHat(wHat, dst []complex128, nu float64) error {
	if err := ws.nonlinearHat(wHat, dst); err != nil {
		return err
	}
	for idx := 0; idx < ws.nn; idx++ {
		dst[idx] -= complex(nu*ws.k2[idx], 0) * wHat[idx]
	}
	return nil
}

// diagnostics computes E = 0.5*∫|u|^2, Ω = 0.5*∫ω^2, max|∇·u|, and advective CFL.
func (ws *nsWorkspace) diagnostics(wHat []complex128, dt, dx float64) (energy, enstrophy, maxDiv, advCFL float64, err error) {
	if err = ws.poissonSolve(wHat); err != nil {
		return 0, 0, 0, 0, err
	}

	// Recompute spectral divergence i*kx*û + i*ky*v̂ from wHat.
	n := ws.n
	for i := 0; i < n; i++ {
		kx := ws.k[i]
		row := i * n
		for j := 0; j < n; j++ {
			ky := ws.k[j]
			idx := row + j
			psi := wHat[idx] * complex(ws.invK2[idx], 0)
			uH := complex(0, ky) * psi
			vH := complex(0, -kx) * psi
			ws.adv[idx] = complex(0, kx)*uH + complex(0, ky)*vH
		}
	}
	if err = fft2D(ws.adv, n, true); err != nil {
		return 0, 0, 0, 0, err
	}
	for idx := 0; idx < ws.nn; idx++ {
		d := math.Abs(real(ws.adv[idx]))
		if d > maxDiv {
			maxDiv = d
		}
	}

	// Transform ω̂ to physical ω for exact quadrature consistency.
	copy(ws.adv, wHat)
	if err = fft2D(ws.adv, n, true); err != nil {
		return 0, 0, 0, 0, err
	}

	area := dx * dx
	sumU2 := 0.0
	sumW2 := 0.0
	maxU := 0.0
	maxV := 0.0
	for idx := 0; idx < ws.nn; idx++ {
		u := ws.u[idx]
		v := ws.v[idx]
		w := real(ws.adv[idx])
		sumU2 += u*u + v*v
		sumW2 += w * w
		if au := math.Abs(u); au > maxU {
			maxU = au
		}
		if av := math.Abs(v); av > maxV {
			maxV = av
		}
	}
	energy = 0.5 * sumU2 * area
	enstrophy = 0.5 * sumW2 * area
	advCFL = dt * (maxU/dx + maxV/dx)
	return energy, enstrophy, maxDiv, advCFL, nil
}

// NavierStokes2D solves the 2D incompressible Navier-Stokes equations in
// vorticity-streamfunction form on [0, 2π)^2 with an N x N (N = 2^m) periodic grid.
// Enforces strict advective CFL < 0.5 and viscous CFL ν*dt/dx^2 < 0.25,
// returning E_CFL_VIOLATION if either bound is violated.
func NavierStokes2D(cfg NS2DConfig) (NS2DResult, error) {
	if !isPow2(cfg.N) || cfg.N < 4 {
		return NS2DResult{}, domainErr(fmt.Sprintf("grid size N must be a power of 2 >= 4, got %d", cfg.N))
	}
	if !isFinite(cfg.Nu) || cfg.Nu < 0 {
		return NS2DResult{}, domainErr(fmt.Sprintf("viscosity nu must be finite and >= 0, got %g", cfg.Nu))
	}
	if !isFinite(cfg.Dt) || cfg.Dt <= 0 {
		return NS2DResult{}, domainErr(fmt.Sprintf("time step dt must be finite and > 0, got %g", cfg.Dt))
	}
	if cfg.Steps < 0 {
		return NS2DResult{}, domainErr(fmt.Sprintf("steps must be >= 0, got %d", cfg.Steps))
	}
	nn := cfg.N * cfg.N
	if len(cfg.Omega0) != nn {
		return NS2DResult{}, domainErr(fmt.Sprintf("Omega0 length %d does not match %d*%d", len(cfg.Omega0), cfg.N, cfg.N))
	}
	for i, w := range cfg.Omega0 {
		if !isFinite(w) {
			return NS2DResult{}, domainErr(fmt.Sprintf("non-finite initial vorticity at index %d: %g", i, w))
		}
	}

	scheme := cfg.Scheme
	if scheme == "" {
		scheme = NSSchemeRK4
	}
	if scheme != NSSchemeRK4 && scheme != NSSchemeAB2CN {
		return NS2DResult{}, domainErr(fmt.Sprintf("unknown NavierStokes2D scheme: %q", scheme))
	}

	dx := NS2DDx(cfg.N)
	const (
		advLimit  = 0.5
		diffLimit = NS2DDiffLimit
	)
	diffCFL := NS2DDiffCFL(cfg.Nu, cfg.Dt, cfg.N) // shared with the static checker
	if diffCFL >= diffLimit {
		return NS2DResult{}, cflViolation("ns2d_"+string(scheme), diffCFL, diffLimit, "nu*dt/dx^2 must be < 0.25")
	}

	ws := newNSWorkspace(cfg.N)
	wHat := make([]complex128, nn)
	for i := 0; i < nn; i++ {
		wHat[i] = complex(cfg.Omega0[i], 0)
	}
	if err := fft2D(wHat, cfg.N, false); err != nil {
		return NS2DResult{}, err
	}
	// Remove zero-mean drift mode to keep streamfunction gauge clean.
	wHat[0] = 0

	e0, om0, maxDiv, advCFL, err := ws.diagnostics(wHat, cfg.Dt, dx)
	if err != nil {
		return NS2DResult{}, err
	}
	if advCFL >= advLimit {
		return NS2DResult{}, cflViolation("ns2d_"+string(scheme), advCFL, advLimit, "initial dt*(max|u|/dx + max|v|/dy) must be < 0.5")
	}
	maxAdvCFL := advCFL
	maxDivAll := maxDiv
	maxDissErr := 0.0

	eHist := make([]float64, 0, cfg.Steps+1)
	omHist := make([]float64, 0, cfg.Steps+1)
	eHist = append(eHist, e0)
	omHist = append(omHist, om0)
	ePrev, omPrev := e0, om0

	switch scheme {
	case NSSchemeRK4:
		k1 := make([]complex128, nn)
		k2 := make([]complex128, nn)
		k3 := make([]complex128, nn)
		k4 := make([]complex128, nn)
		tmp := make([]complex128, nn)
		halfDt := complex(0.5*cfg.Dt, 0)
		dtC := complex(cfg.Dt, 0)
		sixthDt := complex(cfg.Dt/6.0, 0)

		for step := 0; step < cfg.Steps; step++ {
			if err := ws.rhsHat(wHat, k1, cfg.Nu); err != nil {
				return NS2DResult{}, err
			}
			for i := 0; i < nn; i++ {
				tmp[i] = wHat[i] + halfDt*k1[i]
			}
			if err := ws.rhsHat(tmp, k2, cfg.Nu); err != nil {
				return NS2DResult{}, err
			}
			for i := 0; i < nn; i++ {
				tmp[i] = wHat[i] + halfDt*k2[i]
			}
			if err := ws.rhsHat(tmp, k3, cfg.Nu); err != nil {
				return NS2DResult{}, err
			}
			for i := 0; i < nn; i++ {
				tmp[i] = wHat[i] + dtC*k3[i]
			}
			if err := ws.rhsHat(tmp, k4, cfg.Nu); err != nil {
				return NS2DResult{}, err
			}
			for i := 0; i < nn; i++ {
				wHat[i] += sixthDt * (k1[i] + 2*k2[i] + 2*k3[i] + k4[i])
			}
			wHat[0] = 0

			e, om, d, cfl, err := ws.diagnostics(wHat, cfg.Dt, dx)
			if err != nil {
				return NS2DResult{}, err
			}
			if !isFinite(e) || !isFinite(om) {
				return NS2DResult{}, cflViolation("ns2d_rk4", math.Inf(1), advLimit, fmt.Sprintf("non-finite state at step %d", step+1))
			}
			if cfl > maxAdvCFL {
				maxAdvCFL = cfl
			}
			if cfl >= advLimit {
				return NS2DResult{}, cflViolation("ns2d_rk4", cfl, advLimit, fmt.Sprintf("step %d: dt*(max|u|/dx + max|v|/dy) must be < 0.5", step+1))
			}
			if d > maxDivAll {
				maxDivAll = d
			}
			dEdt := (e - ePrev) / cfg.Dt
			diss := math.Abs(dEdt + 2.0*cfg.Nu*0.5*(om+omPrev))
			if diss > maxDissErr {
				maxDissErr = diss
			}
			ePrev, omPrev = e, om
			eHist = append(eHist, e)
			omHist = append(omHist, om)
		}

	case NSSchemeAB2CN:
		nlCur := make([]complex128, nn)
		nlPrev := make([]complex128, nn)
		halfNuDt := 0.5 * cfg.Nu * cfg.Dt

		for step := 0; step < cfg.Steps; step++ {
			if err := ws.nonlinearHat(wHat, nlCur); err != nil {
				return NS2DResult{}, err
			}
			if step == 0 {
				// First step: forward Euler advection + CN diffusion.
				for i := 0; i < nn; i++ {
					num := (1.0-halfNuDt*ws.k2[i])*real(wHat[i]) + cfg.Dt*real(nlCur[i])
					numI := (1.0-halfNuDt*ws.k2[i])*imag(wHat[i]) + cfg.Dt*imag(nlCur[i])
					den := 1.0 + halfNuDt*ws.k2[i]
					wHat[i] = complex(num/den, numI/den)
				}
			} else {
				// AB2 advection + CN diffusion.
				for i := 0; i < nn; i++ {
					advR := 1.5*real(nlCur[i]) - 0.5*real(nlPrev[i])
					advI := 1.5*imag(nlCur[i]) - 0.5*imag(nlPrev[i])
					numR := (1.0-halfNuDt*ws.k2[i])*real(wHat[i]) + cfg.Dt*advR
					numI := (1.0-halfNuDt*ws.k2[i])*imag(wHat[i]) + cfg.Dt*advI
					den := 1.0 + halfNuDt*ws.k2[i]
					wHat[i] = complex(numR/den, numI/den)
				}
			}
			wHat[0] = 0
			nlPrev, nlCur = nlCur, nlPrev

			e, om, d, cfl, err := ws.diagnostics(wHat, cfg.Dt, dx)
			if err != nil {
				return NS2DResult{}, err
			}
			if !isFinite(e) || !isFinite(om) {
				return NS2DResult{}, cflViolation("ns2d_ab2_cn", math.Inf(1), advLimit, fmt.Sprintf("non-finite state at step %d", step+1))
			}
			if cfl > maxAdvCFL {
				maxAdvCFL = cfl
			}
			if cfl >= advLimit {
				return NS2DResult{}, cflViolation("ns2d_ab2_cn", cfl, advLimit, fmt.Sprintf("step %d: dt*(max|u|/dx + max|v|/dy) must be < 0.5", step+1))
			}
			if d > maxDivAll {
				maxDivAll = d
			}
			dEdt := (e - ePrev) / cfg.Dt
			diss := math.Abs(dEdt + 2.0*cfg.Nu*0.5*(om+omPrev))
			if diss > maxDissErr {
				maxDissErr = diss
			}
			ePrev, omPrev = e, om
			eHist = append(eHist, e)
			omHist = append(omHist, om)
		}
	}

	// Transform final ω, ψ, u, v to physical space.
	if err := ws.poissonSolve(wHat); err != nil {
		return NS2DResult{}, err
	}
	uOut := make([]float64, nn)
	vOut := make([]float64, nn)
	copy(uOut, ws.u)
	copy(vOut, ws.v)

	psiBuf := make([]complex128, nn)
	copy(psiBuf, ws.psiH)
	if err := fft2D(psiBuf, cfg.N, true); err != nil {
		return NS2DResult{}, err
	}
	psiOut := make([]float64, nn)
	for i := 0; i < nn; i++ {
		psiOut[i] = real(psiBuf[i])
	}

	wBuf := make([]complex128, nn)
	copy(wBuf, wHat)
	if err := fft2D(wBuf, cfg.N, true); err != nil {
		return NS2DResult{}, err
	}
	omegaOut := make([]float64, nn)
	for i := 0; i < nn; i++ {
		omegaOut[i] = real(wBuf[i])
	}

	tEnd := float64(cfg.Steps) * cfg.Dt
	exactErr := 0.0
	if cfg.Exact != nil {
		for i := 0; i < cfg.N; i++ {
			x := float64(i) * dx
			for j := 0; j < cfg.N; j++ {
				y := float64(j) * dx
				errVal := math.Abs(omegaOut[i*cfg.N+j] - cfg.Exact(x, y, tEnd))
				if errVal > exactErr {
					exactErr = errVal
				}
			}
		}
	}

	ratio := 0.0
	if e0 > 0 {
		ratio = ePrev / e0
	}
	mon := Monitor{
		Scheme:      "ns2d_" + string(scheme),
		CFL:         maxAdvCFL,
		CFLLimit:    advLimit,
		MaxDiv:      maxDivAll,
		Energy0:     e0,
		EnergyEnd:   ePrev,
		EnergyRatio: ratio,
		Enstrophy0:  om0,
		Enstrophy:   omPrev,
		ExactErr:    exactErr,
		Violation:   false,
	}
	return NS2DResult{
		Omega:            omegaOut,
		U:                uOut,
		V:                vOut,
		Psi:              psiOut,
		N:                cfg.N,
		T:                tEnd,
		AdvCFL:           maxAdvCFL,
		DiffCFL:          diffCFL,
		DissipationErr:   maxDissErr,
		EnergyHistory:    eHist,
		EnstrophyHistory: omHist,
		Monitor:          mon,
		Dims:             NS2DDims(),
	}, nil
}

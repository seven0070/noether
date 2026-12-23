package pde

import (
	"fmt"
	"math"
	"math/big"
	"noether/internal/diag"
	"noether/internal/dim"
)

// Heat1DScheme selects the time integrator for the 1D heat equation.
type Heat1DScheme string

const (
	HeatFTCS Heat1DScheme = "ftcs"
	HeatCN   Heat1DScheme = "cn"
)

// Burgers1DScheme selects the spatial flux discretization for 1D viscous Burgers.
type Burgers1DScheme string

const (
	BurgersRusanov Burgers1DScheme = "rusanov"
	BurgersUpwind  Burgers1DScheme = "upwind"
)

// PDE1DResult holds the evolved 1D field, grid coordinates, final time,
// stability/conservation diagnostics, and SI dimension metadata.
type PDE1DResult struct {
	U       []float64
	X       []float64
	T       float64
	Monitor Monitor
	Dims    map[string]dim.Vec
}

// Heat1DConfig configures the 1D heat equation solver u_t = alpha * u_xx.
type Heat1DConfig struct {
	U0       []float64
	L        float64
	Alpha    float64
	Dt       float64
	Steps    int
	Scheme   Heat1DScheme
	BCLeft   float64
	BCRight  float64
	Periodic bool
	Exact    func(x, t float64) float64
}

// Wave1DConfig configures the 1D wave equation solver u_tt = c^2 * u_xx.
type Wave1DConfig struct {
	U0       []float64
	V0       []float64
	L        float64
	C        float64
	Dt       float64
	Steps    int
	BCLeft   float64
	BCRight  float64
	Periodic bool
	Exact    func(x, t float64) float64
}

// Burgers1DConfig configures the 1D viscous Burgers solver u_t + (u^2/2)_x = nu * u_xx.
type Burgers1DConfig struct {
	U0       []float64
	L        float64
	Nu       float64
	Dt       float64
	Steps    int
	Scheme   Burgers1DScheme
	BCLeft   float64
	BCRight  float64
	Periodic bool
	Exact    func(x, t float64) float64
}

// DimDiffusivity returns [alpha] = [nu] = L^2 T^-1.
func DimDiffusivity() dim.Vec {
	return dim.BaseSIPow(dim.L, big.NewRat(2, 1)).Add(dim.BaseSIPow(dim.T, big.NewRat(-1, 1)))
}

// DimVelocity returns [c] = [u] = L T^-1.
func DimVelocity() dim.Vec {
	return dim.BaseSI(dim.L).Sub(dim.BaseSI(dim.T))
}

// DimVorticity returns [omega] = T^-1.
func DimVorticity() dim.Vec {
	return dim.BaseSIPow(dim.T, big.NewRat(-1, 1))
}

// DimStreamfunc returns [psi] = L^2 T^-1.
func DimStreamfunc() dim.Vec {
	return DimDiffusivity()
}

// Heat1DDims returns the SI dimension metadata map for the 1D heat equation.
// uDim defaults to dimensionless if zero.
func Heat1DDims(uDim dim.Vec) map[string]dim.Vec {
	return map[string]dim.Vec{
		"u":     uDim.Canonical(),
		"alpha": DimDiffusivity(),
		"x":     dim.BaseSI(dim.L),
		"t":     dim.BaseSI(dim.T),
	}
}

// Wave1DDims returns the SI dimension metadata map for the 1D wave equation.
func Wave1DDims(uDim dim.Vec) map[string]dim.Vec {
	return map[string]dim.Vec{
		"u": uDim.Canonical(),
		"c": DimVelocity(),
		"x": dim.BaseSI(dim.L),
		"t": dim.BaseSI(dim.T),
	}
}

// Burgers1DDims returns the SI dimension metadata map for 1D viscous Burgers.
func Burgers1DDims() map[string]dim.Vec {
	return map[string]dim.Vec{
		"u":  DimVelocity(),
		"nu": DimDiffusivity(),
		"x":  dim.BaseSI(dim.L),
		"t":  dim.BaseSI(dim.T),
	}
}

func cflViolation(scheme string, cfl, limit float64, detail string) error {
	msg := fmt.Sprintf("CFL violation in %s: cfl=%.6g exceeds limit=%.6g", scheme, cfl, limit)
	if detail != "" {
		msg += " (" + detail + ")"
	}
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:        "E_CFL_VIOLATION",
			Severity:    "error",
			Message:     msg,
			Expected:    fmt.Sprintf("cfl <= %.6g", limit),
			Actual:      fmt.Sprintf("%.6g", cfl),
			ProofStatus: "REFUTED",
		},
	}
}

func domainErr(msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:        "E_RUNTIME_DOMAIN",
			Severity:    "error",
			Message:     msg,
			ProofStatus: "REFUTED",
		},
	}
}

func isFinite(x float64) bool {
	return !math.IsNaN(x) && !math.IsInf(x, 0)
}

func validateGrid1D(u0 []float64, length, dt float64, steps int, periodic bool) ([]float64, float64, error) {
	n := len(u0)
	if n < 3 {
		return nil, 0, domainErr(fmt.Sprintf("grid size must be >= 3, got %d", n))
	}
	if !isFinite(length) || length <= 0 {
		return nil, 0, domainErr(fmt.Sprintf("domain length must be finite and > 0, got %g", length))
	}
	if !isFinite(dt) || dt <= 0 {
		return nil, 0, domainErr(fmt.Sprintf("time step dt must be finite and > 0, got %g", dt))
	}
	if steps < 0 {
		return nil, 0, domainErr(fmt.Sprintf("steps must be >= 0, got %d", steps))
	}
	for i, v := range u0 {
		if !isFinite(v) {
			return nil, 0, domainErr(fmt.Sprintf("non-finite initial value at index %d: %g", i, v))
		}
	}

	x := make([]float64, n)
	dx := GridDx1D(length, n, periodic) // shared with the static checker (cfl.go)
	for i := 0; i < n; i++ {
		x[i] = float64(i) * dx
	}
	return x, dx, nil
}

func energy1D(u []float64, dx float64, periodic bool) float64 {
	sum := 0.0
	n := len(u)
	if periodic {
		for _, v := range u {
			sum += v * v
		}
		return 0.5 * sum * dx
	}
	for i, v := range u {
		w := 1.0
		if i == 0 || i == n-1 {
			w = 0.5
		}
		sum += w * v * v
	}
	return 0.5 * sum * dx
}

func maxAbsErr1D(u, x []float64, t float64, exact func(x, t float64) float64) float64 {
	if exact == nil {
		return 0
	}
	maxErr := 0.0
	for i := range u {
		e := math.Abs(u[i] - exact(x[i], t))
		if e > maxErr {
			maxErr = e
		}
	}
	return maxErr
}

// solveThomas solves the tridiagonal system A*x = rhs in O(n) time.
// sub has length n (sub[0] unused), main has length n, sup has length n (sup[n-1] unused).
func solveThomas(sub, main, sup, rhs []float64) ([]float64, error) {
	n := len(rhs)
	if n == 0 {
		return nil, domainErr("empty tridiagonal system")
	}
	if len(sub) != n || len(main) != n || len(sup) != n {
		return nil, domainErr("tridiagonal vector length mismatch")
	}

	c := make([]float64, n)
	d := make([]float64, n)
	if main[0] == 0 {
		return nil, domainErr("zero pivot in Thomas solver at index 0")
	}
	c[0] = sup[0] / main[0]
	d[0] = rhs[0] / main[0]
	for i := 1; i < n; i++ {
		denom := main[i] - sub[i]*c[i-1]
		if denom == 0 {
			return nil, domainErr(fmt.Sprintf("zero pivot in Thomas solver at index %d", i))
		}
		c[i] = sup[i] / denom
		d[i] = (rhs[i] - sub[i]*d[i-1]) / denom
	}
	x := make([]float64, n)
	x[n-1] = d[n-1]
	for i := n - 2; i >= 0; i-- {
		x[i] = d[i] - c[i]*x[i+1]
	}
	return x, nil
}

// solveCyclicThomas solves a cyclic tridiagonal system with corner entries
// A[0,n-1] = sub0 and A[n-1,0] = supLast using the Sherman-Morrison formula.
func solveCyclicThomas(sub0, supLast float64, sub, main, sup, rhs []float64) ([]float64, error) {
	n := len(rhs)
	if n < 3 {
		return nil, domainErr("cyclic Thomas solver requires n >= 3")
	}
	gamma := -main[0]
	if gamma == 0 {
		gamma = 1.0
	}

	mMod := make([]float64, n)
	copy(mMod, main)
	mMod[0] -= gamma
	mMod[n-1] -= (supLast * sub0) / gamma

	sMod := make([]float64, n)
	copy(sMod, sub)
	sMod[0] = 0
	pMod := make([]float64, n)
	copy(pMod, sup)
	pMod[n-1] = 0

	y, err := solveThomas(sMod, mMod, pMod, rhs)
	if err != nil {
		return nil, err
	}
	u := make([]float64, n)
	u[0] = gamma
	u[n-1] = supLast
	z, err := solveThomas(sMod, mMod, pMod, u)
	if err != nil {
		return nil, err
	}

	vDotY := y[0] + (sub0/gamma)*y[n-1]
	vDotZ := z[0] + (sub0/gamma)*z[n-1]
	denom := 1.0 + vDotZ
	if denom == 0 {
		return nil, domainErr("singular cyclic tridiagonal system")
	}
	fact := vDotY / denom
	x := make([]float64, n)
	for i := 0; i < n; i++ {
		x[i] = y[i] - fact*z[i]
	}
	return x, nil
}

// Heat1D solves u_t = alpha * u_xx on [0, L] using either FTCS (with strict CFL
// guard alpha*dt/dx^2 <= 0.5) or unconditionally stable Crank-Nicolson (Thomas solver).
func Heat1D(cfg Heat1DConfig) (PDE1DResult, error) {
	if !isFinite(cfg.Alpha) || cfg.Alpha < 0 {
		return PDE1DResult{}, domainErr(fmt.Sprintf("diffusivity alpha must be finite and >= 0, got %g", cfg.Alpha))
	}
	x, dx, err := validateGrid1D(cfg.U0, cfg.L, cfg.Dt, cfg.Steps, cfg.Periodic)
	if err != nil {
		return PDE1DResult{}, err
	}
	scheme := cfg.Scheme
	if scheme == "" {
		scheme = HeatFTCS
	}
	if scheme != HeatFTCS && scheme != HeatCN {
		return PDE1DResult{}, domainErr(fmt.Sprintf("unknown Heat1D scheme: %q", scheme))
	}

	r := HeatFTCSCFL(cfg.Alpha, cfg.Dt, cfg.L, len(cfg.U0), cfg.Periodic) // shared with the static checker
	cflLimit := HeatFTCSLimit
	if scheme == HeatFTCS && r > cflLimit {
		return PDE1DResult{}, cflViolation("heat1d_ftcs", r, cflLimit, "alpha*dt/dx^2 must be <= 0.5")
	}
	if scheme == HeatCN {
		// CN is unconditionally stable; keep a finite JSON-safe limit >= r.
		cflLimit = math.Max(0.5, r)
	}

	n := len(cfg.U0)
	u := make([]float64, n)
	copy(u, cfg.U0)
	if !cfg.Periodic {
		u[0] = cfg.BCLeft
		u[n-1] = cfg.BCRight
	}
	e0 := energy1D(u, dx, cfg.Periodic)

	switch scheme {
	case HeatFTCS:
		next := make([]float64, n)
		for step := 0; step < cfg.Steps; step++ {
			if cfg.Periodic {
				for i := 0; i < n; i++ {
					im := (i - 1 + n) % n
					ip := (i + 1) % n
					next[i] = u[i] + r*(u[ip]-2*u[i]+u[im])
				}
			} else {
				next[0] = cfg.BCLeft
				next[n-1] = cfg.BCRight
				for i := 1; i < n-1; i++ {
					next[i] = u[i] + r*(u[i+1]-2*u[i]+u[i-1])
				}
			}
			u, next = next, u
		}

	case HeatCN:
		halfR := 0.5 * r
		if cfg.Periodic {
			sub := make([]float64, n)
			main := make([]float64, n)
			sup := make([]float64, n)
			rhs := make([]float64, n)
			for i := 0; i < n; i++ {
				sub[i] = -halfR
				main[i] = 1.0 + r
				sup[i] = -halfR
			}
			for step := 0; step < cfg.Steps; step++ {
				for i := 0; i < n; i++ {
					im := (i - 1 + n) % n
					ip := (i + 1) % n
					rhs[i] = halfR*u[im] + (1.0-r)*u[i] + halfR*u[ip]
				}
				sol, err := solveCyclicThomas(-halfR, -halfR, sub, main, sup, rhs)
				if err != nil {
					return PDE1DResult{}, err
				}
				u = sol
			}
		} else {
			m := n - 2
			sub := make([]float64, m)
			main := make([]float64, m)
			sup := make([]float64, m)
			rhs := make([]float64, m)
			for i := 0; i < m; i++ {
				if i > 0 {
					sub[i] = -halfR
				}
				main[i] = 1.0 + r
				if i < m-1 {
					sup[i] = -halfR
				}
			}
			for step := 0; step < cfg.Steps; step++ {
				for i := 0; i < m; i++ {
					gi := i + 1
					rhs[i] = halfR*u[gi-1] + (1.0-r)*u[gi] + halfR*u[gi+1]
				}
				rhs[0] += halfR * cfg.BCLeft
				rhs[m-1] += halfR * cfg.BCRight
				sol, err := solveThomas(sub, main, sup, rhs)
				if err != nil {
					return PDE1DResult{}, err
				}
				u[0] = cfg.BCLeft
				u[n-1] = cfg.BCRight
				copy(u[1:n-1], sol)
			}
		}
	}

	tEnd := float64(cfg.Steps) * cfg.Dt
	eEnd := energy1D(u, dx, cfg.Periodic)
	ratio := 0.0
	if e0 > 0 {
		ratio = eEnd / e0
	}
	mon := Monitor{
		Scheme:      "heat1d_" + string(scheme),
		CFL:         r,
		CFLLimit:    cflLimit,
		Energy0:     e0,
		EnergyEnd:   eEnd,
		EnergyRatio: ratio,
		ExactErr:    maxAbsErr1D(u, x, tEnd, cfg.Exact),
		Violation:   false,
	}
	return PDE1DResult{
		U:       u,
		X:       x,
		T:       tEnd,
		Monitor: mon,
		Dims:    Heat1DDims(dim.Dimensionless()),
	}, nil
}

func waveEnergy1D(u, v []float64, c, dx float64, periodic bool) float64 {
	n := len(u)
	c2 := c * c
	sum := 0.0
	if periodic {
		for i := 0; i < n; i++ {
			ip := (i + 1) % n
			ux := (u[ip] - u[i]) / dx
			sum += 0.5 * (v[i]*v[i] + c2*ux*ux) * dx
		}
		return sum
	}
	for i := 0; i < n-1; i++ {
		ux := (u[i+1] - u[i]) / dx
		sum += 0.5 * c2 * ux * ux * dx
	}
	for i := 1; i < n-1; i++ {
		sum += 0.5 * v[i] * v[i] * dx
	}
	return sum
}

// Wave1D solves u_tt = c^2 * u_xx using second-order leapfrog with a strict
// CFL guard |c|*dt/dx <= 1.0 (returning E_CFL_VIOLATION if violated).
func Wave1D(cfg Wave1DConfig) (PDE1DResult, error) {
	if !isFinite(cfg.C) || cfg.C < 0 {
		return PDE1DResult{}, domainErr(fmt.Sprintf("wave speed c must be finite and >= 0, got %g", cfg.C))
	}
	x, dx, err := validateGrid1D(cfg.U0, cfg.L, cfg.Dt, cfg.Steps, cfg.Periodic)
	if err != nil {
		return PDE1DResult{}, err
	}
	n := len(cfg.U0)
	v0 := make([]float64, n)
	if cfg.V0 != nil {
		if len(cfg.V0) != n {
			return PDE1DResult{}, domainErr(fmt.Sprintf("V0 length %d does not match U0 length %d", len(cfg.V0), n))
		}
		for i, v := range cfg.V0 {
			if !isFinite(v) {
				return PDE1DResult{}, domainErr(fmt.Sprintf("non-finite initial velocity at index %d: %g", i, v))
			}
			v0[i] = v
		}
	}

	cfl := WaveCFL(cfg.C, cfg.Dt, cfg.L, len(cfg.U0), cfg.Periodic) // shared with the static checker
	const cflLimit = WaveLimit
	if cfl > cflLimit {
		return PDE1DResult{}, cflViolation("wave1d_leapfrog", cfl, cflLimit, "c*dt/dx must be <= 1.0")
	}

	uPrev := make([]float64, n)
	copy(uPrev, cfg.U0)
	if !cfg.Periodic {
		uPrev[0] = cfg.BCLeft
		uPrev[n-1] = cfg.BCRight
	}
	e0 := waveEnergy1D(uPrev, v0, cfg.C, dx, cfg.Periodic)

	sigma2 := cfl * cfl
	uCur := make([]float64, n)
	if cfg.Steps == 0 {
		copy(uCur, uPrev)
	} else {
		// Second-order Taylor startup for u^1.
		if cfg.Periodic {
			for i := 0; i < n; i++ {
				im := (i - 1 + n) % n
				ip := (i + 1) % n
				uCur[i] = uPrev[i] + cfg.Dt*v0[i] + 0.5*sigma2*(uPrev[ip]-2*uPrev[i]+uPrev[im])
			}
		} else {
			uCur[0] = cfg.BCLeft
			uCur[n-1] = cfg.BCRight
			for i := 1; i < n-1; i++ {
				uCur[i] = uPrev[i] + cfg.Dt*v0[i] + 0.5*sigma2*(uPrev[i+1]-2*uPrev[i]+uPrev[i-1])
			}
		}

		uNext := make([]float64, n)
		for step := 1; step < cfg.Steps; step++ {
			if cfg.Periodic {
				for i := 0; i < n; i++ {
					im := (i - 1 + n) % n
					ip := (i + 1) % n
					uNext[i] = 2*uCur[i] - uPrev[i] + sigma2*(uCur[ip]-2*uCur[i]+uCur[im])
				}
			} else {
				uNext[0] = cfg.BCLeft
				uNext[n-1] = cfg.BCRight
				for i := 1; i < n-1; i++ {
					uNext[i] = 2*uCur[i] - uPrev[i] + sigma2*(uCur[i+1]-2*uCur[i]+uCur[i-1])
				}
			}
			uPrev, uCur, uNext = uCur, uNext, uPrev
		}
	}

	vEnd := make([]float64, n)
	if cfg.Steps > 0 {
		for i := 0; i < n; i++ {
			vEnd[i] = (uCur[i] - uPrev[i]) / cfg.Dt
		}
	} else {
		copy(vEnd, v0)
	}
	eEnd := waveEnergy1D(uCur, vEnd, cfg.C, dx, cfg.Periodic)
	ratio := 0.0
	if e0 > 0 {
		ratio = eEnd / e0
	}
	tEnd := float64(cfg.Steps) * cfg.Dt
	mon := Monitor{
		Scheme:      "wave1d_leapfrog",
		CFL:         cfl,
		CFLLimit:    cflLimit,
		Energy0:     e0,
		EnergyEnd:   eEnd,
		EnergyRatio: ratio,
		ExactErr:    maxAbsErr1D(uCur, x, tEnd, cfg.Exact),
		Violation:   false,
	}
	return PDE1DResult{
		U:       uCur,
		X:       x,
		T:       tEnd,
		Monitor: mon,
		Dims:    Wave1DDims(dim.Dimensionless()),
	}, nil
}

func burgersFlux(uL, uR float64, scheme Burgers1DScheme) float64 {
	fL := 0.5 * uL * uL
	fR := 0.5 * uR * uR
	if scheme == BurgersUpwind {
		// Conservative Godunov/upwind flux for convex f(u) = u^2/2.
		uLP := math.Max(uL, 0)
		uRM := math.Min(uR, 0)
		return math.Max(0.5*uLP*uLP, 0.5*uRM*uRM)
	}
	// Rusanov (local Lax-Friedrichs) flux.
	a := math.Max(math.Abs(uL), math.Abs(uR))
	return 0.5*(fL+fR) - 0.5*a*(uR-uL)
}

func maxAbs(u []float64) float64 {
	m := 0.0
	for _, v := range u {
		if math.IsNaN(v) {
			return math.NaN()
		}
		av := math.Abs(v)
		if av > m {
			m = av
		}
	}
	return m
}

// Burgers1D solves the 1D viscous Burgers equation u_t + (u^2/2)_x = nu * u_xx
// using conservative Rusanov (default) or Godunov upwind flux plus central diffusion.
// Enforces dt*(max|u|/dx + 2*nu/dx^2) <= 1.0 at every step (returning E_CFL_VIOLATION).
func Burgers1D(cfg Burgers1DConfig) (PDE1DResult, error) {
	if !isFinite(cfg.Nu) || cfg.Nu < 0 {
		return PDE1DResult{}, domainErr(fmt.Sprintf("viscosity nu must be finite and >= 0, got %g", cfg.Nu))
	}
	x, dx, err := validateGrid1D(cfg.U0, cfg.L, cfg.Dt, cfg.Steps, cfg.Periodic)
	if err != nil {
		return PDE1DResult{}, err
	}
	scheme := cfg.Scheme
	if scheme == "" {
		scheme = BurgersRusanov
	}
	if scheme != BurgersRusanov && scheme != BurgersUpwind {
		return PDE1DResult{}, domainErr(fmt.Sprintf("unknown Burgers1D scheme: %q", scheme))
	}

	n := len(cfg.U0)
	u := make([]float64, n)
	copy(u, cfg.U0)
	if !cfg.Periodic {
		u[0] = cfg.BCLeft
		u[n-1] = cfg.BCRight
	}
	e0 := energy1D(u, dx, cfg.Periodic)

	const cflLimit = 1.0
	maxCFL := 0.0
	invDx := 1.0 / dx
	invDx2 := invDx * invDx
	checkCFL := func(step int) error {
		uMax := maxAbs(u)
		if !isFinite(uMax) {
			return cflViolation("burgers1d_"+string(scheme), math.Inf(1), cflLimit, fmt.Sprintf("non-finite solution (%g) at step %d", uMax, step))
		}
		cfl := cfg.Dt * (uMax*invDx + 2.0*cfg.Nu*invDx2)
		if !isFinite(cfl) {
			return cflViolation("burgers1d_"+string(scheme), math.Inf(1), cflLimit, fmt.Sprintf("non-finite CFL (%g) at step %d", cfl, step))
		}
		if cfl > maxCFL {
			maxCFL = cfl
		}
		if cfl > cflLimit {
			return cflViolation("burgers1d_"+string(scheme), cfl, cflLimit, fmt.Sprintf("step %d: dt*(max|u|/dx + 2*nu/dx^2) must be <= 1.0", step))
		}
		return nil
	}

	violResult := func() PDE1DResult {
		return PDE1DResult{
			Monitor: Monitor{
				Scheme:    "burgers1d_" + string(scheme),
				CFL:       maxCFL,
				CFLLimit:  cflLimit,
				Violation: true,
			},
		}
	}

	if err := checkCFL(0); err != nil {
		return violResult(), err
	}

	next := make([]float64, n)
	for step := 0; step < cfg.Steps; step++ {
		if cfg.Periodic {
			for i := 0; i < n; i++ {
				im := (i - 1 + n) % n
				ip := (i + 1) % n
				fR := burgersFlux(u[i], u[ip], scheme)
				fL := burgersFlux(u[im], u[i], scheme)
				diff := cfg.Nu * (u[ip] - 2*u[i] + u[im]) * invDx2
				next[i] = u[i] - cfg.Dt*(fR-fL)*invDx + cfg.Dt*diff
			}
		} else {
			next[0] = cfg.BCLeft
			next[n-1] = cfg.BCRight
			for i := 1; i < n-1; i++ {
				fR := burgersFlux(u[i], u[i+1], scheme)
				fL := burgersFlux(u[i-1], u[i], scheme)
				diff := cfg.Nu * (u[i+1] - 2*u[i] + u[i-1]) * invDx2
				next[i] = u[i] - cfg.Dt*(fR-fL)*invDx + cfg.Dt*diff
			}
		}
		u, next = next, u
		if err := checkCFL(step + 1); err != nil {
			return violResult(), err
		}
	}

	tEnd := float64(cfg.Steps) * cfg.Dt
	eEnd := energy1D(u, dx, cfg.Periodic)
	ratio := 0.0
	if e0 > 0 {
		ratio = eEnd / e0
	}
	mon := Monitor{
		Scheme:      "burgers1d_" + string(scheme),
		CFL:         maxCFL,
		CFLLimit:    cflLimit,
		Energy0:     e0,
		EnergyEnd:   eEnd,
		EnergyRatio: ratio,
		ExactErr:    maxAbsErr1D(u, x, tEnd, cfg.Exact),
		Violation:   false,
	}
	return PDE1DResult{
		U:       u,
		X:       x,
		T:       tEnd,
		Monitor: mon,
		Dims:    Burgers1DDims(),
	}, nil
}

package pde

import (
	"errors"
	"math"
	"math/cmplx"
	"noether/internal/diag"
	"testing"
)

func assertDiagCode(t *testing.T, err error, wantCode string) {
	t.Helper()
	if err == nil {
		t.Fatalf("expected error with code %s, got nil", wantCode)
	}
	var re *diag.RuntimeError
	if !errors.As(err, &re) {
		t.Fatalf("expected *diag.RuntimeError with code %s, got %T: %v", wantCode, err, err)
	}
	if re.Diag.Code != wantCode {
		t.Fatalf("expected diagnostic code %s, got %s (%s)", wantCode, re.Diag.Code, re.Diag.Message)
	}
}

func TestFFTLocalRoundTripAndParseval(t *testing.T) {
	// 1D round-trip + Parseval
	n := 16
	orig := make([]complex128, n)
	var eTime float64
	for i := 0; i < n; i++ {
		x := 2.0 * math.Pi * float64(i) / float64(n)
		orig[i] = complex(math.Sin(2*x)+0.5*math.Cos(5*x), 0.25*math.Sin(x))
		eTime += real(orig[i])*real(orig[i]) + imag(orig[i])*imag(orig[i])
	}
	buf := append([]complex128(nil), orig...)
	if err := fft1D(buf, false); err != nil {
		t.Fatalf("fft1D forward failed: %v", err)
	}
	var eFreq float64
	for _, v := range buf {
		eFreq += real(v)*real(v) + imag(v)*imag(v)
	}
	if math.Abs(eTime-eFreq/float64(n)) > 1e-12 {
		t.Fatalf("1D Parseval mismatch: time=%g freq/N=%g", eTime, eFreq/float64(n))
	}
	if err := fft1D(buf, true); err != nil {
		t.Fatalf("fft1D inverse failed: %v", err)
	}
	for i := range orig {
		if cmplx.Abs(buf[i]-orig[i]) > 1e-13 {
			t.Fatalf("1D round-trip mismatch at %d: got %v want %v", i, buf[i], orig[i])
		}
	}

	// Non-power-of-2 guard
	bad := make([]complex128, 12)
	assertDiagCode(t, fft1D(bad, false), "E_FFT_SIZE")
	assertDiagCode(t, fft2D(make([]complex128, 9), 3, false), "E_FFT_SIZE")

	// 2D round-trip
	m := 8
	orig2 := make([]complex128, m*m)
	for i := 0; i < m; i++ {
		x := 2.0 * math.Pi * float64(i) / float64(m)
		for j := 0; j < m; j++ {
			y := 2.0 * math.Pi * float64(j) / float64(m)
			orig2[i*m+j] = complex(math.Cos(x)*math.Cos(2*y), math.Sin(y))
		}
	}
	buf2 := append([]complex128(nil), orig2...)
	if err := fft2D(buf2, m, false); err != nil {
		t.Fatalf("fft2D forward failed: %v", err)
	}
	if err := fft2D(buf2, m, true); err != nil {
		t.Fatalf("fft2D inverse failed: %v", err)
	}
	for i := range orig2 {
		if cmplx.Abs(buf2[i]-orig2[i]) > 1e-13 {
			t.Fatalf("2D round-trip mismatch at %d: got %v want %v", i, buf2[i], orig2[i])
		}
	}
}

func TestHeat1D_FTCS_And_CN_Exact(t *testing.T) {
	alpha := 0.2
	length := math.Pi
	n := 65
	dx := length / float64(n-1)
	u0 := make([]float64, n)
	for i := 0; i < n; i++ {
		u0[i] = math.Sin(float64(i) * dx)
	}
	exact := func(x, t float64) float64 {
		return math.Sin(x) * math.Exp(-alpha*t)
	}

	// FTCS (stable: r = 0.2 * 0.005 / dx^2 ≈ 0.415 <= 0.5)
	resFTCS, err := Heat1D(Heat1DConfig{
		U0:     u0,
		L:      length,
		Alpha:  alpha,
		Dt:     0.005,
		Steps:  200,
		Scheme: HeatFTCS,
		Exact:  exact,
	})
	if err != nil {
		t.Fatalf("Heat1D FTCS failed: %v", err)
	}
	if resFTCS.Monitor.CFL > 0.5 {
		t.Fatalf("expected FTCS CFL <= 0.5, got %g", resFTCS.Monitor.CFL)
	}
	if resFTCS.Monitor.ExactErr > 1e-3 {
		t.Fatalf("Heat1D FTCS ExactErr too large: %g", resFTCS.Monitor.ExactErr)
	}
	if resFTCS.Monitor.EnergyEnd >= resFTCS.Monitor.Energy0 {
		t.Fatalf("expected heat energy decay: E0=%g Eend=%g", resFTCS.Monitor.Energy0, resFTCS.Monitor.EnergyEnd)
	}
	if got := resFTCS.Dims["alpha"].String(); got != "L^2 T^-1" {
		t.Fatalf("unexpected alpha dim: %s", got)
	}

	// Crank-Nicolson with large dt violating FTCS CFL (r ≈ 4.15 > 0.5)
	resCN, err := Heat1D(Heat1DConfig{
		U0:     u0,
		L:      length,
		Alpha:  alpha,
		Dt:     0.05,
		Steps:  20,
		Scheme: HeatCN,
		Exact:  exact,
	})
	if err != nil {
		t.Fatalf("Heat1D CN failed: %v", err)
	}
	if resCN.Monitor.CFL <= 0.5 {
		t.Fatalf("expected CN test to exceed explicit CFL 0.5, got %g", resCN.Monitor.CFL)
	}
	if resCN.Monitor.ExactErr > 1e-3 {
		t.Fatalf("Heat1D CN ExactErr too large: %g", resCN.Monitor.ExactErr)
	}

	// Periodic CN check
	nPer := 64
	lPer := 2.0 * math.Pi
	u0Per := make([]float64, nPer)
	for i := 0; i < nPer; i++ {
		u0Per[i] = math.Sin(float64(i) * lPer / float64(nPer))
	}
	resPer, err := Heat1D(Heat1DConfig{
		U0:       u0Per,
		L:        lPer,
		Alpha:    alpha,
		Dt:       0.05,
		Steps:    20,
		Scheme:   HeatCN,
		Periodic: true,
		Exact:    exact,
	})
	if err != nil {
		t.Fatalf("Heat1D periodic CN failed: %v", err)
	}
	if resPer.Monitor.ExactErr > 1e-3 {
		t.Fatalf("Heat1D periodic CN ExactErr too large: %g", resPer.Monitor.ExactErr)
	}

	// FTCS CFL violation guard
	_, err = Heat1D(Heat1DConfig{
		U0:     u0,
		L:      length,
		Alpha:  alpha,
		Dt:     0.02, // r ≈ 1.66 > 0.5
		Steps:  10,
		Scheme: HeatFTCS,
	})
	assertDiagCode(t, err, "E_CFL_VIOLATION")
}

func TestWave1D_Leapfrog_Exact_And_CFL(t *testing.T) {
	c := 1.5
	length := math.Pi
	n := 101
	dx := length / float64(n-1)
	u0 := make([]float64, n)
	for i := 0; i < n; i++ {
		u0[i] = math.Sin(float64(i) * dx)
	}
	exact := func(x, t float64) float64 {
		return math.Sin(x) * math.Cos(c*t)
	}

	dt := 0.8 * dx / c
	res, err := Wave1D(Wave1DConfig{
		U0:    u0,
		L:     length,
		C:     c,
		Dt:    dt,
		Steps: 100,
		Exact: exact,
	})
	if err != nil {
		t.Fatalf("Wave1D leapfrog failed: %v", err)
	}
	if res.Monitor.ExactErr > 1e-3 {
		t.Fatalf("Wave1D ExactErr too large: %g", res.Monitor.ExactErr)
	}
	if math.Abs(res.Monitor.EnergyRatio-1.0) > 0.05 {
		t.Fatalf("Wave1D energy drift too large: EnergyRatio=%g", res.Monitor.EnergyRatio)
	}
	if got := res.Dims["c"].String(); got != "L^1 T^-1" {
		t.Fatalf("unexpected wave speed dim: %s", got)
	}

	// CFL violation guard (c*dt/dx > 1.0)
	_, err = Wave1D(Wave1DConfig{
		U0:    u0,
		L:     length,
		C:     c,
		Dt:    1.1 * dx / c,
		Steps: 10,
	})
	assertDiagCode(t, err, "E_CFL_VIOLATION")
}

func TestBurgers1D_ShockSteepening_And_CFL(t *testing.T) {
	n := 128
	length := 2.0 * math.Pi
	dx := length / float64(n)
	nu := 0.02
	u0 := make([]float64, n)
	for i := 0; i < n; i++ {
		u0[i] = math.Sin(float64(i) * dx)
	}
	maxGrad := func(u []float64) float64 {
		mg := 0.0
		for i := 0; i < len(u); i++ {
			ip := (i + 1) % len(u)
			g := math.Abs((u[ip] - u[i]) / dx)
			if g > mg {
				mg = g
			}
		}
		return mg
	}
	mass := func(u []float64) float64 {
		s := 0.0
		for _, v := range u {
			s += v
		}
		return s * dx
	}
	grad0 := maxGrad(u0)
	mass0 := mass(u0)

	for _, scheme := range []Burgers1DScheme{BurgersRusanov, BurgersUpwind} {
		res, err := Burgers1D(Burgers1DConfig{
			U0:       u0,
			L:        length,
			Nu:       nu,
			Dt:       0.01,
			Steps:    120, // t = 1.2 > shock formation time t* = 1.0
			Scheme:   scheme,
			Periodic: true,
		})
		if err != nil {
			t.Fatalf("Burgers1D (%s) failed: %v", scheme, err)
		}
		gradEnd := maxGrad(res.U)
		if gradEnd <= 3.0*grad0 {
			t.Fatalf("Burgers1D (%s) expected shock steepening: grad0=%g gradEnd=%g", scheme, grad0, gradEnd)
		}
		if res.Monitor.EnergyEnd >= res.Monitor.Energy0 {
			t.Fatalf("Burgers1D (%s) expected dissipative energy decay: E0=%g Eend=%g", scheme, res.Monitor.Energy0, res.Monitor.EnergyEnd)
		}
		if math.Abs(mass(res.U)-mass0) > 1e-12 {
			t.Fatalf("Burgers1D (%s) mass not conserved: m0=%g mend=%g", scheme, mass0, mass(res.U))
		}
		if res.Monitor.CFL > 1.0 {
			t.Fatalf("Burgers1D (%s) CFL exceeded limit: %g", scheme, res.Monitor.CFL)
		}
	}

	// CFL violation guard
	_, err := Burgers1D(Burgers1DConfig{
		U0:       u0,
		L:        length,
		Nu:       nu,
		Dt:       0.1,
		Steps:    5,
		Periodic: true,
	})
	assertDiagCode(t, err, "E_CFL_VIOLATION")
}

func TestNavierStokes2D_TaylorGreen_And_CFL(t *testing.T) {
	const (
		n     = 32
		nu    = 0.05
		dt    = 0.01
		steps = 100
	)
	w0 := TaylorGreenInit(n)
	exact := func(x, y, t float64) float64 {
		return TaylorGreenExact(x, y, t, nu)
	}

	for _, scheme := range []NSScheme{NSSchemeRK4, NSSchemeAB2CN} {
		res, err := NavierStokes2D(NS2DConfig{
			N:      n,
			Nu:     nu,
			Dt:     dt,
			Steps:  steps,
			Omega0: w0,
			Scheme: scheme,
			Exact:  exact,
		})
		if err != nil {
			t.Fatalf("NS2D Taylor-Green (%s) failed: %v", scheme, err)
		}
		t.Logf("Taylor-Green (%s) N=%d nu=%g t=%g: ExactErr=%.3e MaxDiv=%.3e E0=%.6f Eend=%.6f Ratio=%.6f DissErr=%.3e AdvCFL=%.4f DiffCFL=%.4f",
			scheme, n, nu, res.T, res.Monitor.ExactErr, res.Monitor.MaxDiv,
			res.Monitor.Energy0, res.Monitor.EnergyEnd, res.Monitor.EnergyRatio,
			res.DissipationErr, res.AdvCFL, res.DiffCFL)

		if res.Monitor.ExactErr >= 1e-6 {
			t.Fatalf("NS2D (%s) ExactErr %.3e >= 1e-6", scheme, res.Monitor.ExactErr)
		}
		if res.Monitor.MaxDiv >= 1e-12 {
			t.Fatalf("NS2D (%s) MaxDiv %.3e >= 1e-12", scheme, res.Monitor.MaxDiv)
		}
		if res.Monitor.EnergyEnd >= res.Monitor.Energy0 {
			t.Fatalf("NS2D (%s) expected energy decay: E0=%g Eend=%g", scheme, res.Monitor.Energy0, res.Monitor.EnergyEnd)
		}
		for i := 1; i < len(res.EnergyHistory); i++ {
			if res.EnergyHistory[i] > res.EnergyHistory[i-1]+1e-14 {
				t.Fatalf("NS2D (%s) non-monotonic energy at step %d: %g -> %g", scheme, i, res.EnergyHistory[i-1], res.EnergyHistory[i])
			}
		}
		if res.Dims["omega"].String() != "T^-1" {
			t.Fatalf("unexpected omega dim: %s", res.Dims["omega"].String())
		}
		if res.Dims["psi"].String() != "L^2 T^-1" {
			t.Fatalf("unexpected psi dim: %s", res.Dims["psi"].String())
		}
		if res.Dims["nu"].String() != "L^2 T^-1" {
			t.Fatalf("unexpected nu dim: %s", res.Dims["nu"].String())
		}
	}

	// Advective CFL violation: dt*(max|u|/dx + max|v|/dy) >= 0.5
	_, err := NavierStokes2D(NS2DConfig{
		N:      n,
		Nu:     0.001,
		Dt:     0.1,
		Steps:  1,
		Omega0: w0,
	})
	assertDiagCode(t, err, "E_CFL_VIOLATION")

	// Viscous CFL violation: nu*dt/dx^2 >= 0.25 (while keeping advective CFL small)
	dx := 2.0 * math.Pi / float64(n)
	_, err = NavierStokes2D(NS2DConfig{
		N:      n,
		Nu:     2.0,
		Dt:     0.3 * dx * dx / 2.0,
		Steps:  1,
		Omega0: w0,
	})
	assertDiagCode(t, err, "E_CFL_VIOLATION")
}

func TestNavierStokes2D_DoubleShear_VortexMerging(t *testing.T) {
	const (
		n     = 64
		nu    = 0.01
		dt    = 0.01
		steps = 150
	)
	w0 := DoubleShearInit(n)
	res, err := NavierStokes2D(NS2DConfig{
		N:      n,
		Nu:     nu,
		Dt:     dt,
		Steps:  steps,
		Omega0: w0,
		Scheme: NSSchemeRK4,
	})
	if err != nil {
		t.Fatalf("NS2D DoubleShear failed: %v", err)
	}
	t.Logf("DoubleShear (rk4) N=%d nu=%g t=%g: MaxDiv=%.3e E0=%.6f Eend=%.6f Ratio=%.6f Om0=%.6f OmEnd=%.6f DissErr=%.3e AdvCFL=%.4f DiffCFL=%.4f",
		n, nu, res.T, res.Monitor.MaxDiv, res.Monitor.Energy0, res.Monitor.EnergyEnd,
		res.Monitor.EnergyRatio, res.Monitor.Enstrophy0, res.Monitor.Enstrophy,
		res.DissipationErr, res.AdvCFL, res.DiffCFL)

	if res.Monitor.MaxDiv >= 1e-12 {
		t.Fatalf("DoubleShear MaxDiv %.3e >= 1e-12", res.Monitor.MaxDiv)
	}
	if res.Monitor.EnergyEnd >= res.Monitor.Energy0 {
		t.Fatalf("DoubleShear expected energy decay: E0=%g Eend=%g", res.Monitor.Energy0, res.Monitor.EnergyEnd)
	}
	if res.Monitor.Enstrophy > res.Monitor.Enstrophy0+1e-9 {
		t.Fatalf("DoubleShear expected bounded/decaying enstrophy: Om0=%g OmEnd=%g", res.Monitor.Enstrophy0, res.Monitor.Enstrophy)
	}
	if res.DissipationErr > 1e-2 {
		t.Fatalf("DoubleShear dissipation identity error too large: %.3e", res.DissipationErr)
	}
	if res.Monitor.CFL >= res.Monitor.CFLLimit {
		t.Fatalf("DoubleShear CFL %.4f >= %.4f", res.Monitor.CFL, res.Monitor.CFLLimit)
	}
}

func TestBurgers1D_NonFinitePropagation(t *testing.T) {
	if m := maxAbs([]float64{1, math.NaN(), 2}); !math.IsNaN(m) {
		t.Fatalf("maxAbs with NaN = %v, want NaN", m)
	}
	if m := maxAbs([]float64{math.Inf(1), math.NaN()}); !math.IsNaN(m) {
		t.Fatalf("maxAbs with +Inf and NaN = %v, want NaN", m)
	}
	if m := maxAbs([]float64{1, math.Inf(-1), 2}); !math.IsInf(m, 1) {
		t.Fatalf("maxAbs with -Inf = %v, want +Inf", m)
	}

	for _, scheme := range []Burgers1DScheme{BurgersRusanov, BurgersUpwind} {
		res, err := Burgers1D(Burgers1DConfig{
			U0:     []float64{0, 1e200, 0},
			L:      2.0,
			Nu:     0.0,
			Dt:     1e-201,
			Steps:  2,
			Scheme: scheme,
		})
		assertDiagCode(t, err, "E_CFL_VIOLATION")
		if !res.Monitor.Violation {
			t.Fatalf("Burgers1D(%s) non-finite case: expected Monitor.Violation=true", scheme)
		}
	}
}

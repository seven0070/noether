package sim

import (
	"math"
	"testing"
)

func TestKepler100OrbitsComparison(t *testing.T) {
	const (
		gm    = 1.0
		m     = 1.0
		a     = 1.0
		e     = 0.6
		dt    = 0.01
		steps = 62832 // ~100 * 2*pi / 0.01
	)
	sys := KeplerSystem(gm, m)
	init := KeplerInitialState(gm, m, a, e)

	// Exact initial energy should be -gm*m/(2*a) = -0.5.
	h0 := sys.H(init.Q, init.P)
	if math.Abs(h0-(-0.5)) > 1e-14 {
		t.Fatalf("Kepler H0 = %.16g, want -0.5", h0)
	}

	eulerRes, err := Integrate(sys, init, Config{Method: Euler, DT: dt, Steps: steps, Tol: 1e-3})
	if err != nil {
		t.Fatalf("Euler failed: %v", err)
	}
	rk4Res, err := Integrate(sys, init, Config{Method: RK4, DT: dt, Steps: steps, Tol: 1e-3})
	if err != nil {
		t.Fatalf("RK4 failed: %v", err)
	}
	verletRes, err := Integrate(sys, init, Config{Method: Verlet, DT: dt, Steps: steps, Tol: 1e-2})
	if err != nil {
		t.Fatalf("Verlet failed: %v", err)
	}
	yoshidaRes, err := Integrate(sys, init, Config{Method: Yoshida4, DT: dt, Steps: steps, Tol: 1e-5})
	if err != nil {
		t.Fatalf("Yoshida4 failed: %v", err)
	}

	t.Logf("Euler:    MaxDH=%.3e EndDH=%.3e MaxDL=%.3e Slope=%.3e Liouv=%.3e Symp=%.3e Viol=%v",
		eulerRes.Monitor.MaxDH, eulerRes.Monitor.EndDH, eulerRes.Monitor.MaxDL,
		eulerRes.Monitor.DriftSlope, eulerRes.Monitor.LiouvilleErr, eulerRes.Monitor.SymplecticErr, eulerRes.Monitor.Violation)
	t.Logf("RK4:      MaxDH=%.3e EndDH=%.3e MaxDL=%.3e Slope=%.3e Liouv=%.3e Symp=%.3e Viol=%v",
		rk4Res.Monitor.MaxDH, rk4Res.Monitor.EndDH, rk4Res.Monitor.MaxDL,
		rk4Res.Monitor.DriftSlope, rk4Res.Monitor.LiouvilleErr, rk4Res.Monitor.SymplecticErr, rk4Res.Monitor.Violation)
	t.Logf("Verlet:   MaxDH=%.3e EndDH=%.3e MaxDL=%.3e Slope=%.3e Liouv=%.3e Symp=%.3e Viol=%v",
		verletRes.Monitor.MaxDH, verletRes.Monitor.EndDH, verletRes.Monitor.MaxDL,
		verletRes.Monitor.DriftSlope, verletRes.Monitor.LiouvilleErr, verletRes.Monitor.SymplecticErr, verletRes.Monitor.Violation)
	t.Logf("Yoshida4: MaxDH=%.3e EndDH=%.3e MaxDL=%.3e Slope=%.3e Liouv=%.3e Symp=%.3e Viol=%v",
		yoshidaRes.Monitor.MaxDH, yoshidaRes.Monitor.EndDH, yoshidaRes.Monitor.MaxDL,
		yoshidaRes.Monitor.DriftSlope, yoshidaRes.Monitor.LiouvilleErr, yoshidaRes.Monitor.SymplecticErr, yoshidaRes.Monitor.Violation)

	// Euler must blow up and flag violation.
	if !eulerRes.Monitor.Violation {
		t.Fatalf("expected Euler drift violation")
	}
	if !math.IsNaN(eulerRes.Monitor.MaxDH) && !math.IsInf(eulerRes.Monitor.MaxDH, 0) && eulerRes.Monitor.MaxDH < 0.4 {
		t.Fatalf("expected Euler to blow up (H0=-0.5 -> near unbound), got MaxDH=%.3e", eulerRes.Monitor.MaxDH)
	}

	// RK4 must exhibit positive secular energy drift over 100 orbits.
	if rk4Res.Monitor.DriftSlope <= 0 {
		t.Fatalf("expected RK4 positive secular drift slope, got %.3e", rk4Res.Monitor.DriftSlope)
	}

	// Verlet and Yoshida4 must conserve angular momentum to ~1e-13.
	if verletRes.Monitor.MaxDL > 1e-12 {
		t.Fatalf("Verlet angular momentum error too large: %.3e", verletRes.Monitor.MaxDL)
	}
	if yoshidaRes.Monitor.MaxDL > 1e-12 {
		t.Fatalf("Yoshida4 angular momentum error too large: %.3e", yoshidaRes.Monitor.MaxDL)
	}

	// Yoshida4 must dramatically beat RK4 at end energy error and max energy error.
	if yoshidaRes.Monitor.EndDH >= rk4Res.Monitor.EndDH {
		t.Fatalf("expected Yoshida4 EndDH (%.3e) < RK4 EndDH (%.3e)", yoshidaRes.Monitor.EndDH, rk4Res.Monitor.EndDH)
	}
	if yoshidaRes.Monitor.MaxDH >= rk4Res.Monitor.MaxDH {
		t.Fatalf("expected Yoshida4 MaxDH (%.3e) < RK4 MaxDH (%.3e)", yoshidaRes.Monitor.MaxDH, rk4Res.Monitor.MaxDH)
	}
	if yoshidaRes.Monitor.Violation {
		t.Fatalf("unexpected Yoshida4 violation: MaxDH=%.3e", yoshidaRes.Monitor.MaxDH)
	}

	// Symplectic Jacobian checks: Verlet and Yoshida4 preserve area & symplectic form far better than Euler.
	if verletRes.Monitor.LiouvilleErr > 1e-8 || verletRes.Monitor.SymplecticErr > 1e-7 {
		t.Fatalf("Verlet symplectic check failed: Liouv=%.3e Symp=%.3e",
			verletRes.Monitor.LiouvilleErr, verletRes.Monitor.SymplecticErr)
	}
	if yoshidaRes.Monitor.LiouvilleErr > 1e-8 || yoshidaRes.Monitor.SymplecticErr > 1e-7 {
		t.Fatalf("Yoshida4 symplectic check failed: Liouv=%.3e Symp=%.3e",
			yoshidaRes.Monitor.LiouvilleErr, yoshidaRes.Monitor.SymplecticErr)
	}
	if eulerRes.Monitor.LiouvilleErr <= yoshidaRes.Monitor.LiouvilleErr {
		t.Fatalf("expected Euler LiouvilleErr (%.3e) > Yoshida4 (%.3e)",
			eulerRes.Monitor.LiouvilleErr, yoshidaRes.Monitor.LiouvilleErr)
	}
}

func TestHarmonicOscillatorAndGeneralFallback(t *testing.T) {
	sys := HarmonicSystem(1.0, 1.0)
	init := State{Q: []float64{1.0}, P: []float64{0.0}}

	// Exact solution after 10 periods (T = 2*pi): q = 1, p = 0.
	const periods = 10
	const steps = 10000
	dt := (periods * 2.0 * math.Pi) / steps

	yoshidaRes, err := Integrate(sys, init, Config{Method: Yoshida4, DT: dt, Steps: steps, Tol: 1e-8})
	if err != nil {
		t.Fatalf("Harmonic Yoshida4 failed: %v", err)
	}
	if yoshidaRes.Monitor.MaxDH > 1e-10 {
		t.Fatalf("Harmonic Yoshida4 MaxDH too high: %.3e", yoshidaRes.Monitor.MaxDH)
	}
	if math.Abs(yoshidaRes.Final.Q[0]-1.0) > 1e-8 || math.Abs(yoshidaRes.Final.P[0]) > 1e-8 {
		t.Fatalf("Harmonic final state = (%v, %v), want (1, 0)", yoshidaRes.Final.Q, yoshidaRes.Final.P)
	}
	if yoshidaRes.Monitor.MaxDL != 0 {
		t.Fatalf("1D oscillator MaxDL = %v, want 0", yoshidaRes.Monitor.MaxDL)
	}
	if yoshidaRes.Monitor.MaxDP <= 0 {
		t.Fatalf("expected non-zero MaxDP for oscillator, got %v", yoshidaRes.Monitor.MaxDP)
	}

	// Non-separable fallback (GradQ/GradP only) works for Euler and RK4, rejected for Verlet/Yoshida4.
	genSys := System{
		Names: sys.Names,
		DimQ:  sys.DimQ,
		DimP:  sys.DimP,
		H:     sys.H,
		GradQ: sys.GradQ,
		GradP: sys.GradP,
	}
	rk4Gen, err := Integrate(genSys, init, Config{Method: RK4, DT: dt, Steps: steps, Tol: 1e-6})
	if err != nil {
		t.Fatalf("general RK4 failed: %v", err)
	}
	if rk4Gen.Monitor.MaxDH > 1e-8 {
		t.Fatalf("general RK4 MaxDH too high: %.3e", rk4Gen.Monitor.MaxDH)
	}
	if _, err := Integrate(genSys, init, Config{Method: Euler, DT: dt, Steps: 100}); err != nil {
		t.Fatalf("general Euler failed: %v", err)
	}
	if _, err := Integrate(genSys, init, Config{Method: Verlet, DT: dt, Steps: 10}); err == nil {
		t.Fatal("expected error for Verlet without Vel/Force")
	}
	if _, err := Integrate(genSys, init, Config{Method: Yoshida4, DT: dt, Steps: 10}); err == nil {
		t.Fatal("expected error for Yoshida4 without Vel/Force")
	}
}

func TestIntegrateValidationAndZeroSteps(t *testing.T) {
	sys := HarmonicSystem(1.0, 1.0)
	init := State{Q: []float64{2.0}, P: []float64{-1.0}}

	// Zero steps returns initial state untouched.
	res, err := Integrate(sys, init, Config{Method: "", DT: 0, Steps: 0})
	if err != nil {
		t.Fatalf("zero-step Integrate failed: %v", err)
	}
	if res.Method != Yoshida4 {
		t.Fatalf("default method = %q, want %q", res.Method, Yoshida4)
	}
	if res.Final.Q[0] != 2.0 || res.Final.P[0] != -1.0 {
		t.Fatalf("zero-step mutated state: %+v", res.Final)
	}
	if res.Monitor.LiouvilleErr != 0 || res.Monitor.SymplecticErr != 0 {
		t.Fatalf("zero-step variational errs should be 0, got %+v", res.Monitor)
	}

	// Ensure caller's init slices are not mutated.
	_, err = Integrate(sys, init, Config{Method: Verlet, DT: 0.01, Steps: 100})
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if init.Q[0] != 2.0 || init.P[0] != -1.0 {
		t.Fatalf("Integrate mutated caller's initial state: %+v", init)
	}

	// Error cases.
	if _, err := Integrate(sys, State{Q: []float64{1}, P: nil}, Config{DT: 0.01, Steps: 1}); err == nil {
		t.Fatal("expected error for mismatched Q/P lengths")
	}
	if _, err := Integrate(sys, init, Config{Method: "bogus", DT: 0.01, Steps: 1}); err == nil {
		t.Fatal("expected error for unknown method")
	}
	if _, err := Integrate(sys, init, Config{Method: Verlet, DT: 0, Steps: 5}); err == nil {
		t.Fatal("expected error for dt=0 with steps>0")
	}
	if _, err := Integrate(sys, init, Config{Method: Verlet, DT: 0.01, Steps: -1}); err == nil {
		t.Fatal("expected error for negative steps")
	}
}

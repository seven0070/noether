package ode

import (
	"math/big"
	"testing"

	"noether/internal/num"
	"noether/internal/sym"
)

func mustParse(t *testing.T, s string) sym.Expr {
	t.Helper()
	e, err := sym.ParseExpr(s)
	if err != nil {
		t.Fatalf("ParseExpr(%q) failed: %v", s, err)
	}
	return e
}

func TestExponentialEnclosure(t *testing.T) {
	// y' = y, y(0) = 1 over [0, 1] -> exact y(1) = e.
	rhs := mustParse(t, "y")
	cfg := Config{
		RHS:      []sym.Expr{rhs},
		Vars:     []string{"y"},
		T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
		Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
		StepSize: num.NewRat(1, 16),
		Steps:    16,
		Order:    6,
		Prec:     128,
	}

	res, err := Enclose(cfg)
	if err != nil {
		t.Fatalf("Enclose failed: %v", err)
	}
	if !res.Verified {
		t.Fatalf("expected Verified=true")
	}
	if err := VerifyEnclosure(cfg, res); err != nil {
		t.Fatalf("VerifyEnclosure failed: %v", err)
	}

	last := res.Steps[len(res.Steps)-1]
	yOut := last.YOut[0]
	eIV := num.IVConstE(128)
	if !eIV.IsSubset(yOut) {
		t.Fatalf("YOut %s does not strictly enclose e %s", yOut, eIV)
	}
	w := yOut.Width()
	t.Logf("exp y(1): steps=%d order=%d width=%.3e YOut=%s", len(res.Steps), cfg.Order, w, yOut)
	if w >= 1e-6 {
		t.Fatalf("expected enclosure width < 1e-6 with order 6, got %.3e", w)
	}
}

func TestHarmonicOscillator(t *testing.T) {
	// x' = v, v' = -x, x(0) = 1, v(0) = 0 over [0, 2*pi] (101 steps of 1/16 = 6.3125 > 2*pi).
	cfg := Config{
		RHS: []sym.Expr{
			mustParse(t, "v"),
			mustParse(t, "-x"),
		},
		Vars:     []string{"x", "v"},
		T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
		Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128), num.NewIntervalFromInt(num.NewInt(0), 128)},
		StepSize: num.NewRat(1, 16),
		Steps:    101,
		Order:    6,
		Prec:     128,
	}

	res, err := Enclose(cfg)
	if err != nil {
		t.Fatalf("Enclose failed: %v", err)
	}
	if !res.Verified {
		t.Fatalf("expected Verified=true")
	}
	if err := VerifyEnclosure(cfg, res); err != nil {
		t.Fatalf("VerifyEnclosure failed: %v", err)
	}

	one := num.NewIntervalFromInt(num.NewInt(1), 128)
	maxXW, maxVW, maxEW := 0.0, 0.0, 0.0
	for i, st := range res.Steps {
		cosT, err := num.IVCos(st.T1)
		if err != nil {
			t.Fatalf("step %d IVCos failed: %v", i, err)
		}
		sinT, err := num.IVSin(st.T1)
		if err != nil {
			t.Fatalf("step %d IVSin failed: %v", i, err)
		}
		negSinT := sinT.Neg()

		xOut := st.YOut[0]
		vOut := st.YOut[1]
		if !cosT.IsSubset(xOut) {
			t.Fatalf("step %d t=%s: x=%s does not contain cos(t)=%s", i, st.T1, xOut, cosT)
		}
		if !negSinT.IsSubset(vOut) {
			t.Fatalf("step %d t=%s: v=%s does not contain -sin(t)=%s", i, st.T1, vOut, negSinT)
		}

		x2, err := xOut.PowInt(2)
		if err != nil {
			t.Fatalf("step %d x^2 failed: %v", i, err)
		}
		v2, err := vOut.PowInt(2)
		if err != nil {
			t.Fatalf("step %d v^2 failed: %v", i, err)
		}
		energy := x2.Add(v2)
		if !one.IsSubset(energy) {
			t.Fatalf("step %d t=%s: energy=%s does not contain 1", i, st.T1, energy)
		}

		if w := xOut.Width(); w > maxXW {
			maxXW = w
		}
		if w := vOut.Width(); w > maxVW {
			maxVW = w
		}
		if w := energy.Width(); w > maxEW {
			maxEW = w
		}
	}

	last := res.Steps[len(res.Steps)-1]
	t.Logf("harmonic [0, %.4f]: steps=%d order=%d final_w(x)=%.3e final_w(v)=%.3e max_w(x)=%.3e max_w(v)=%.3e max_w(E)=%.3e",
		last.T1.HiFloat(), len(res.Steps), cfg.Order, last.YOut[0].Width(), last.YOut[1].Width(), maxXW, maxVW, maxEW)
}

func TestNonlinearRiccatiExact(t *testing.T) {
	// y' = y^2, y(0) = 1 over [0, 0.5] -> exact y(0.5) = 1/(1-0.5) = 2.
	two := num.NewIntervalFromInt(num.NewInt(2), 128)

	t.Run("fine_steps", func(t *testing.T) {
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "y^2")},
			Vars:     []string{"y"},
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
			StepSize: num.NewRat(1, 20),
			Steps:    10,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !two.IsSubset(yOut) {
			t.Fatalf("YOut %s does not strictly contain 2", yOut)
		}
		t.Logf("riccati fine y(0.5): steps=%d width=%.3e YOut=%s", len(res.Steps), yOut.Width(), yOut)
	})

	t.Run("adaptive_halving_single_coarse_step", func(t *testing.T) {
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "y^2")},
			Vars:     []string{"y"},
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
			StepSize: num.NewRat(1, 2),
			Steps:    1,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !two.IsSubset(yOut) {
			t.Fatalf("YOut %s does not strictly contain 2", yOut)
		}
		t.Logf("riccati coarse+halving y(0.5): substeps=%d width=%.3e YOut=%s", len(res.Steps), yOut.Width(), yOut)
	})
}

func TestBlowUpMustFailToCertify(t *testing.T) {
	// y' = y^2, y(0) = 1 blows up at t = 1; integrating over [0, 1.2] MUST fail!
	cases := []struct {
		name  string
		h     *num.Rat
		steps int
	}{
		{"twelve_tenths", num.NewRat(1, 10), 12},
		{"single_step", num.NewRat(6, 5), 1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cfg := Config{
				RHS:      []sym.Expr{mustParse(t, "y^2")},
				Vars:     []string{"y"},
				T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
				Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
				StepSize: tc.h,
				Steps:    tc.steps,
				Order:    6,
				Prec:     128,
			}
			res, err := Enclose(cfg)
			if err == nil {
				t.Fatalf("expected error on blow-up ODE over [0, 1.2], got Verified=%v steps=%d final=%s",
					res.Verified, len(res.Steps), res.Steps[len(res.Steps)-1].YOut[0])
			}
			if res != nil {
				t.Fatalf("expected nil result on certification failure, got %+v", res)
			}
			t.Logf("blow-up rejected cleanly: %v", err)
		})
	}
}

func TestTaylorOperators(t *testing.T) {
	t.Run("non_autonomous_cos_t", func(t *testing.T) {
		// y' = cos(t), y(0) = 0 -> y(1) = sin(1).
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "cos(t)")},
			Vars:     []string{"y"},
			TimeVar:  "t",
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 8),
			Steps:    8,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		sin1, _ := num.IVSin(num.NewIntervalFromInt(num.NewInt(1), 128))
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !sin1.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose sin(1)=%s", yOut, sin1)
		}
		t.Logf("cos(t) -> sin(1): width=%.3e", yOut.Width())
	})

	t.Run("exp_and_ln", func(t *testing.T) {
		// y' = exp(-y), y(0) = 0 -> y(1) = ln(2).
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "exp(-y)")},
			Vars:     []string{"y"},
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 8),
			Steps:    8,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		ln2 := num.IVLn2(128)
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !ln2.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose ln(2)=%s", yOut, ln2)
		}
		t.Logf("exp(-y) -> ln(2): width=%.3e", yOut.Width())
	})

	t.Run("div_and_sqrt", func(t *testing.T) {
		// y' = 1 / (2*sqrt(y)), y(0) = 1 -> y(t) = (1 + 3*t/4)^(2/3), so y(3) = (13/4)^(2/3).
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "1 / (2 * sqrt(y))")},
			Vars:     []string{"y"},
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
			StepSize: num.NewRat(1, 8),
			Steps:    24,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		base := num.NewIntervalFromRat(num.NewRat(13, 4), 128)
		exact, err := base.PowRat(num.NewRat(2, 3))
		if err != nil {
			t.Fatalf("PowRat failed: %v", err)
		}
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !exact.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose (13/4)^(2/3)=%s", yOut, exact)
		}
		t.Logf("1/(2*sqrt(y)) -> (13/4)^(2/3): width=%.3e YOut=%s", yOut.Width(), yOut)
	})

	t.Run("div_and_sqrt_time", func(t *testing.T) {
		// y' = 1 / (2*sqrt(1+t)), y(0) = 1 -> y(t) = sqrt(1+t), so y(3) = 2.
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "1 / (2 * sqrt(1 + t))")},
			Vars:     []string{"y"},
			TimeVar:  "t",
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
			StepSize: num.NewRat(1, 8),
			Steps:    24,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		two := num.NewIntervalFromInt(num.NewInt(2), 128)
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !two.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose 2", yOut)
		}
		t.Logf("1/(2*sqrt(1+t)) -> 2: width=%.3e YOut=%s", yOut.Width(), yOut)
	})

	t.Run("ln_rhs", func(t *testing.T) {
		// y' = ln(t), y(1) = 0 -> y(2) = 2*ln(2) - 1.
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "ln(t)")},
			Vars:     []string{"y"},
			TimeVar:  "t",
			T0:       num.NewIntervalFromInt(num.NewInt(1), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 8),
			Steps:    8,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		exact := num.IVLn2(128).Mul(num.NewIntervalFromInt(num.NewInt(2), 128)).Sub(num.NewIntervalFromInt(num.NewInt(1), 128))
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !exact.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose 2*ln(2)-1=%s", yOut, exact)
		}
		t.Logf("ln(t) -> 2*ln(2)-1: width=%.3e", yOut.Width())
	})

	t.Run("sin_of_state", func(t *testing.T) {
		// y' = sin(y), y(0) = 0 -> exact y(t) = 0 identically for all t.
		cfg := Config{
			RHS:      []sym.Expr{mustParse(t, "sin(y)")},
			Vars:     []string{"y"},
			T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 4),
			Steps:    4,
			Order:    6,
			Prec:     128,
		}
		res, err := Enclose(cfg)
		if err != nil {
			t.Fatalf("Enclose failed: %v", err)
		}
		if err := VerifyEnclosure(cfg, res); err != nil {
			t.Fatalf("VerifyEnclosure failed: %v", err)
		}
		zero := num.NewIntervalFromInt(num.NewInt(0), 128)
		yOut := res.Steps[len(res.Steps)-1].YOut[0]
		if !zero.IsSubset(yOut) {
			t.Fatalf("YOut %s does not enclose 0", yOut)
		}
		t.Logf("sin(y) eq -> 0: width=%.3e", yOut.Width())
	})
}

func TestVerifyEnclosureRejectsTampering(t *testing.T) {
	cfg := Config{
		RHS:      []sym.Expr{mustParse(t, "y")},
		Vars:     []string{"y"},
		T0:       num.NewIntervalFromInt(num.NewInt(0), 128),
		Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
		StepSize: num.NewRat(1, 8),
		Steps:    4,
		Order:    5,
		Prec:     128,
	}
	res, err := Enclose(cfg)
	if err != nil {
		t.Fatalf("Enclose failed: %v", err)
	}

	// 1. Tamper YOut to be too narrow.
	badOut := cloneResult(res)
	mid := badOut.Steps[0].YOut[0].Midpoint()
	badOut.Steps[0].YOut[0], _ = num.NewInterval(mid, mid, 128)
	if err := VerifyEnclosure(cfg, badOut); err == nil {
		t.Fatalf("expected VerifyEnclosure to reject narrowed YOut")
	}

	// 2. Tamper YHull to violate Picard-Lindelof.
	badHull := cloneResult(res)
	badHull.Steps[0].YHull[0] = num.NewIntervalFromInt(num.NewInt(1), 128)
	if err := VerifyEnclosure(cfg, badHull); err == nil {
		t.Fatalf("expected VerifyEnclosure to reject invalid YHull")
	}

	// 3. Break contiguity.
	badContig := cloneResult(res)
	badContig.Steps[1].T0 = badContig.Steps[1].T0.Add(num.NewIntervalFromBigRat(big.NewRat(1, 100), 128))
	if err := VerifyEnclosure(cfg, badContig); err == nil {
		t.Fatalf("expected VerifyEnclosure to reject broken T0 contiguity")
	}

	// 4. Truncate final step.
	truncated := &Result{Steps: res.Steps[:len(res.Steps)-1], Verified: true}
	if err := VerifyEnclosure(cfg, truncated); err == nil {
		t.Fatalf("expected VerifyEnclosure to reject truncated trajectory")
	}

	// 5. Unverified flag.
	unver := cloneResult(res)
	unver.Verified = false
	if err := VerifyEnclosure(cfg, unver); err == nil {
		t.Fatalf("expected VerifyEnclosure to reject Verified=false")
	}
}

func TestConfigValidationAndSingularity(t *testing.T) {
	y := mustParse(t, "y")
	one := []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)}
	zero := num.NewIntervalFromInt(num.NewInt(0), 128)

	invalidConfigs := []Config{
		{Vars: []string{"y"}, Y0: one, StepSize: num.NewRat(1, 10), Steps: 1},
		{RHS: []sym.Expr{y}, Vars: []string{"x", "y"}, Y0: one, StepSize: num.NewRat(1, 10), Steps: 1},
		{RHS: []sym.Expr{y, y}, Vars: []string{"y", "y"}, Y0: []*num.Interval{zero, zero}, StepSize: num.NewRat(1, 10), Steps: 1},
		{RHS: []sym.Expr{y}, Vars: []string{"y"}, TimeVar: "y", Y0: one, StepSize: num.NewRat(1, 10), Steps: 1},
		{RHS: []sym.Expr{y}, Vars: []string{"y"}, Y0: one, StepSize: num.NewRat(0, 1), Steps: 1},
		{RHS: []sym.Expr{y}, Vars: []string{"y"}, Y0: one, StepSize: num.NewRat(1, 10), Steps: 0},
		{RHS: []sym.Expr{y}, Vars: []string{"y"}, Y0: one, StepSize: num.NewRat(1, 10), Steps: 1, Order: 9},
		// Singularity at initial state: 1/y at y=0
		{RHS: []sym.Expr{mustParse(t, "1/y")}, Vars: []string{"y"}, Y0: []*num.Interval{zero}, StepSize: num.NewRat(1, 10), Steps: 1},
		// Non-differentiable sqrt at y=0
		{RHS: []sym.Expr{mustParse(t, "sqrt(y)")}, Vars: []string{"y"}, Y0: []*num.Interval{zero}, StepSize: num.NewRat(1, 10), Steps: 1},
	}
	for i, cfg := range invalidConfigs {
		if _, err := Enclose(cfg); err == nil {
			t.Fatalf("invalid config %d unexpectedly succeeded", i)
		}
	}
}

func cloneResult(r *Result) *Result {
	steps := make([]Step, len(r.Steps))
	for i, s := range r.Steps {
		steps[i] = Step{
			T0:    s.T0.Clone(),
			T1:    s.T1.Clone(),
			YIn:   cloneIVSlice(s.YIn),
			YHull: cloneIVSlice(s.YHull),
			YOut:  cloneIVSlice(s.YOut),
			Order: s.Order,
		}
	}
	return &Result{Steps: steps, Verified: r.Verified}
}

func cloneIVSlice(in []*num.Interval) []*num.Interval {
	out := make([]*num.Interval, len(in))
	for i, iv := range in {
		out[i] = iv.Clone()
	}
	return out
}

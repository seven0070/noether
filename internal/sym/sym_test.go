package sym

import (
	"math"
	"math/big"
	"strings"
	"testing"

	"noether/internal/dim"
	"noether/internal/num"
)

func mustParse(t *testing.T, s string) Expr {
	t.Helper()
	e, err := ParseExpr(s)
	if err != nil {
		t.Fatalf("ParseExpr(%q) failed: %v", s, err)
	}
	return e
}

func makeDim(l, m, tm int64) dim.Vec {
	var v dim.Vec
	if l != 0 {
		v.SI[dim.L] = big.NewRat(l, 1)
	}
	if m != 0 {
		v.SI[dim.M] = big.NewRat(m, 1)
	}
	if tm != 0 {
		v.SI[dim.T] = big.NewRat(tm, 1)
	}
	return v
}

func TestParseExprRoundTripAndPrecedence(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"-x^2", "-x^2"},
		{"-(x^2)", "-x^2"},
		{"(-x)^2", "x^2"},
		{"2^3^2", "512"},
		{"2^-3", "1/8"},
		{"0.1 + 0.2 - 0.3", "0"},
		{"(a + b) * (a - b)", "(a + b)*(a - b)"},
		{"sin(x) + cos(2*y) - exp(-z) + ln(w) + sqrt(r) + abs(u)", ""},
		{"1/2*m*(rd^2 + r^2*phid^2) + k/r", ""},
		{"x^4 - x^3 + x^2 - x + 1", ""},
	}
	for _, tc := range cases {
		e := mustParse(t, tc.in)
		if tc.want != "" && e.String() != tc.want {
			t.Errorf("ParseExpr(%q).String() = %q, want %q", tc.in, e.String(), tc.want)
		}
		reparsed := mustParse(t, e.String())
		if !Equal(e, reparsed) {
			t.Errorf("round-trip mismatch for %q -> %q -> %q", tc.in, e.String(), reparsed.String())
		}
	}

	// Verify right-associativity with variables: a^b^c == a^(b^c)
	abc := mustParse(t, "a^b^c")
	abcWant := Pow(Var("a"), Pow(Var("b"), Var("c")))
	if !Equal(abc, abcWant) {
		t.Errorf("a^b^c parsed as %s, want %s", abc, abcWant)
	}

	// Verify invalid expressions are rejected cleanly.
	bad := []string{"", "1 +", "(x + 1", "foo(x)", "sin(1, 2)", "x y", "2.", "1e"}
	for _, s := range bad {
		if _, err := ParseExpr(s); err == nil {
			t.Errorf("ParseExpr(%q) expected error, got nil", s)
		}
	}
}

func TestSoundSimplification(t *testing.T) {
	// MUST NOT simplify sqrt(x^2) to x or (x^2)^(1/2) to x.
	s1 := mustParse(t, "sqrt(x^2)")
	if Equal(s1, Var("x")) {
		t.Fatalf("unsound simplification: sqrt(x^2) became %s", s1)
	}
	if _, ok := s1.(*CallExpr); !ok {
		t.Fatalf("expected CallExpr for sqrt(x^2), got %T (%s)", s1, s1)
	}
	v, err := EvalFloat(s1, map[string]float64{"x": -3})
	if err != nil || v != 3 {
		t.Fatalf("EvalFloat(sqrt(x^2), x=-3) = %v, err=%v; want 3", v, err)
	}

	s2 := Pow(PowInt(Var("x"), 2), ConstRat(big.NewRat(1, 2)))
	if Equal(s2, Var("x")) {
		t.Fatalf("unsound simplification: (x^2)^(1/2) became %s", s2)
	}

	// Exact rational sqrt SHOULD fold.
	s3 := Call("sqrt", ConstRat(big.NewRat(9, 16)))
	if r, ok := IsConst(s3); !ok || r.Cmp(big.NewRat(3, 4)) != 0 {
		t.Fatalf("sqrt(9/16) = %s, want 3/4", s3)
	}
}

func TestPolyIdentitiesAndSOS(t *testing.T) {
	// (a+b)*(a-b) - (a^2 - b^2) == 0
	lhs := mustParse(t, "(a + b)*(a - b) - (a^2 - b^2)")
	p, err := FromExpr(lhs)
	if err != nil {
		t.Fatalf("FromExpr failed: %v", err)
	}
	if !p.IsZero() {
		t.Fatalf("expected zero poly, got %s", p.String())
	}

	proved, residual, witness, err := PolyEq(mustParse(t, "(a + b)*(a - b)"), mustParse(t, "a^2 - b^2"))
	if err != nil || !proved || witness != nil {
		t.Fatalf("PolyEq diff-of-squares failed: proved=%v residual=%v witness=%v err=%v", proved, residual, witness, err)
	}

	// SOS expansion identity:
	// x^4 - x^3 + x^2 - x + 1 == (x^2 - x/2)^2 + 3/4*(x - 2/3)^2 + 2/3
	sosLHS := mustParse(t, "x^4 - x^3 + x^2 - x + 1")
	sosRHS := mustParse(t, "(x^2 - x/2)^2 + (3/4)*(x - 2/3)^2 + 2/3")
	proved, residual, witness, err = PolyEq(sosLHS, sosRHS)
	if err != nil || !proved {
		t.Fatalf("SOS identity failed: proved=%v residual=%v witness=%v err=%v", proved, residual, witness, err)
	}

	// Non-identity with verified witness.
	proved, residual, witness, err = PolyEq(mustParse(t, "(x + 1)^2"), mustParse(t, "x^2 + 1"))
	if err != nil || proved || witness == nil {
		t.Fatalf("expected refutation with witness, got proved=%v res=%v w=%v err=%v", proved, residual, witness, err)
	}
	rp, _ := FromExpr(residual)
	if rp.Eval(witness).Sign() == 0 {
		t.Fatalf("witness %v does not refute residual %s", witness, residual)
	}
}

func TestFracCrossMultiplyEquality(t *testing.T) {
	// (x^2 - 1)/(x - 1) == x + 1 (via cross-multiplication, zero multivar GCD)
	f1, err := FromExprFrac(mustParse(t, "(x^2 - 1)/(x - 1)"))
	if err != nil {
		t.Fatalf("FromExprFrac f1 failed: %v", err)
	}
	f2, err := FromExprFrac(mustParse(t, "x + 1"))
	if err != nil {
		t.Fatalf("FromExprFrac f2 failed: %v", err)
	}
	eq, diff := EqualFrac(f1, f2)
	if !eq || !diff.IsZero() {
		t.Fatalf("EqualFrac failed: eq=%v diff=%s", eq, diff)
	}

	// Distinct rational functions: 1/(x - 1) != 1/(x + 1), witness must avoid x=1 and x=-1!
	proved, residual, witness, err := PolyEq(mustParse(t, "1/(x - 1)"), mustParse(t, "1/(x + 1)"))
	if err != nil || proved || witness == nil {
		t.Fatalf("expected rational refutation, got proved=%v res=%v w=%v err=%v", proved, residual, witness, err)
	}
	xVal, _ := witness["x"].Float64()
	if xVal == 1 || xVal == -1 {
		t.Fatalf("witness hits denominator zero: x=%v", xVal)
	}
	resVal, err := EvalRat(residual, witness)
	if err != nil || resVal.Sign() == 0 {
		t.Fatalf("residual %s evaluated at witness %v = %v (err=%v), want nonzero", residual, witness, resVal, err)
	}

	// Division by zero polynomial rejected.
	if _, err := FromExprFrac(mustParse(t, "1/(x - x)")); err == nil {
		t.Fatalf("expected division by zero error")
	}
}

func TestDiffGradJacobianHessianTaylor(t *testing.T) {
	// d/dx (sin(x^2)) = 2*x*cos(x^2)
	d := Diff(mustParse(t, "sin(x^2)"), "x")
	want := mustParse(t, "2*x*cos(x^2)")
	if !Equal(d, want) {
		t.Errorf("Diff(sin(x^2), x) = %s, want %s", d, want)
	}

	// d/dx (ln(x^3)) = 3/x
	dln := Diff(mustParse(t, "ln(x^3)"), "x")
	if eq, res, _, err := PolyEq(dln, mustParse(t, "3/x")); err != nil || !eq {
		t.Errorf("Diff(ln(x^3), x) = %s (residual=%s, err=%v), want 3/x", dln, res, err)
	}

	// d/dx (sqrt(x)) = 1/(2*sqrt(x))
	dsq := Diff(mustParse(t, "sqrt(x)"), "x")
	v1, err := EvalFloat(dsq, map[string]float64{"x": 4})
	if err != nil || math.Abs(v1-0.25) > 1e-12 {
		t.Errorf("Diff(sqrt(x)) at x=4 = %v (err=%v), want 0.25", v1, err)
	}

	// d/dx (tan(x)) = 1/cos(x)^2
	dtan := Diff(mustParse(t, "tan(x)"), "x")
	v2, err := EvalFloat(dtan, map[string]float64{"x": 0.5})
	wantTan := 1.0 / (math.Cos(0.5) * math.Cos(0.5))
	if err != nil || math.Abs(v2-wantTan) > 1e-12 {
		t.Errorf("Diff(tan(x)) at 0.5 = %v (err=%v), want %v", v2, err, wantTan)
	}

	// Gradient & Hessian of f = x^2*y + 3*y^2
	f := mustParse(t, "x^2*y + 3*y^2")
	g := Grad(f, []string{"x", "y"})
	if ok, _, _, _ := PolyEq(g[0], mustParse(t, "2*x*y")); !ok {
		t.Errorf("grad[0] = %s, want 2*x*y", g[0])
	}
	if ok, _, _, _ := PolyEq(g[1], mustParse(t, "x^2 + 6*y")); !ok {
		t.Errorf("grad[1] = %s, want x^2 + 6*y", g[1])
	}
	H := Hessian(f, []string{"x", "y"})
	if ok, _, _, _ := PolyEq(H[0][0], mustParse(t, "2*y")); !ok {
		t.Errorf("H[0][0] = %s, want 2*y", H[0][0])
	}
	if ok, _, _, _ := PolyEq(H[0][1], mustParse(t, "2*x")); !ok {
		t.Errorf("H[0][1] = %s, want 2*x", H[0][1])
	}
	if ok, _, _, _ := PolyEq(H[1][0], mustParse(t, "2*x")); !ok {
		t.Errorf("H[1][0] = %s, want 2*x", H[1][0])
	}
	if ok, _, _, _ := PolyEq(H[1][1], mustParse(t, "6")); !ok {
		t.Errorf("H[1][1] = %s, want 6", H[1][1])
	}

	// Jacobian of [x*y, x^2 - y]
	J := Jacobian([]Expr{mustParse(t, "x*y"), mustParse(t, "x^2 - y")}, []string{"x", "y"})
	if ok, _, _, _ := PolyEq(J[1][0], mustParse(t, "2*x")); !ok {
		t.Errorf("J[1][0] = %s, want 2*x", J[1][0])
	}

	// Taylor series of exp(x) at 0 to order 4: 1 + x + x^2/2 + x^3/6 + x^4/24
	texp, err := Taylor(mustParse(t, "exp(x)"), "x", ConstInt(0), 4)
	if err != nil {
		t.Fatalf("Taylor(exp) failed: %v", err)
	}
	if ok, res, _, err := PolyEq(texp, mustParse(t, "1 + x + x^2/2 + x^3/6 + x^4/24")); err != nil || !ok {
		t.Errorf("Taylor(exp, 0, 4) = %s (res=%s, err=%v)", texp, res, err)
	}

	// Taylor series of sin(x) at 0 to order 5: x - x^3/6 + x^5/120
	tsin, err := Taylor(mustParse(t, "sin(x)"), "x", ConstInt(0), 5)
	if err != nil {
		t.Fatalf("Taylor(sin) failed: %v", err)
	}
	if ok, res, _, err := PolyEq(tsin, mustParse(t, "x - x^3/6 + x^5/120")); err != nil || !ok {
		t.Errorf("Taylor(sin, 0, 5) = %s (res=%s, err=%v)", tsin, res, err)
	}
}

func TestEvalIntervalOutwardSound(t *testing.T) {
	xIV := ivFromRat(big.NewRat(1, 2), 128)
	env := map[string]*num.Interval{"x": xIV}

	checks := []struct {
		expr string
		want float64
	}{
		{"x^2 + 1/3", 0.25 + 1.0/3.0},
		{"exp(x)", math.Exp(0.5)},
		{"ln(x + 1)", math.Log(1.5)},
		{"sin(x)", math.Sin(0.5)},
		{"cos(x)", math.Cos(0.5)},
		{"tan(x)", math.Tan(0.5)},
		{"sqrt(x + 1)", math.Sqrt(1.5)},
		{"abs(-x)", 0.5},
		{"exp(6*x)", math.Exp(3.0)},
		{"exp(-6*x)", math.Exp(-3.0)},
		{"ln(20*x)", math.Log(10.0)},
		{"sin(20*x)", math.Sin(10.0)},
		{"cos(20*x)", math.Cos(10.0)},
		{"sin(200*x)", math.Sin(100.0)},
	}
	for _, tc := range checks {
		iv, err := EvalInterval(mustParse(t, tc.expr), env, 128)
		if err != nil {
			t.Fatalf("EvalInterval(%q) failed: %v", tc.expr, err)
		}
		lo, _ := iv.Lo.Float64()
		hi, _ := iv.Hi.Float64()
		if lo > tc.want+1e-13 || hi < tc.want-1e-13 {
			t.Errorf("EvalInterval(%q) = [%g, %g] does not enclose %g", tc.expr, lo, hi, tc.want)
		}
		if hi-lo > 1e-25 {
			// Verify high precision enclosure is tight (at 128 bits width << 1e-25).
			t.Errorf("EvalInterval(%q) unexpectedly wide: width=%g", tc.expr, hi-lo)
		}
	}

	// Verify quintic x^5 - x - 1 changes sign around root 1.1673039782614187.
	qExpr := mustParse(t, "x^5 - x - 1")
	loVal, err := EvalInterval(qExpr, map[string]*num.Interval{"x": ivFromRat(big.NewRat(11673, 10000), 128)}, 128)
	if err != nil || loVal.Hi.Sign() >= 0 {
		t.Errorf("expected f(1.1673) < 0, got %v err=%v", loVal, err)
	}
	hiVal, err := EvalInterval(qExpr, map[string]*num.Interval{"x": ivFromRat(big.NewRat(11674, 10000), 128)}, 128)
	if err != nil || hiVal.Lo.Sign() <= 0 {
		t.Errorf("expected f(1.1674) > 0, got %v err=%v", hiVal, err)
	}

	// Wide sin interval spanning pi/2 and 3*pi/2 must enclose [-1, 1].
	wide := &num.Interval{
		Lo:   newF(128, big.ToNegativeInf).SetInt64(0),
		Hi:   newF(128, big.ToPositiveInf).SetInt64(7),
		Prec: 128,
	}
	sWide, err := EvalInterval(mustParse(t, "sin(x)"), map[string]*num.Interval{"x": wide}, 128)
	if err != nil {
		t.Fatalf("EvalInterval(sin wide) failed: %v", err)
	}
	if sWide.Lo.Cmp(big.NewFloat(-1)) != 0 || sWide.Hi.Cmp(big.NewFloat(1)) != 0 {
		t.Errorf("sin([0,7]) = [%s, %s], want [-1, 1]", sWide.Lo.Text('g', 10), sWide.Hi.Text('g', 10))
	}
	// Domain errors
	if _, err := EvalInterval(mustParse(t, "ln(x)"), map[string]*num.Interval{"x": ivFromInt(0, 128)}, 128); err == nil {
		t.Errorf("expected domain error for ln(0)")
	}
	if _, err := EvalInterval(mustParse(t, "sqrt(x)"), map[string]*num.Interval{"x": ivFromInt(-1, 128)}, 128); err == nil {
		t.Errorf("expected domain error for sqrt(-1)")
	}
}

func TestUnitPreservingDual(t *testing.T) {
	dimL := makeDim(1, 0, 0)
	dimM := makeDim(0, 1, 0)
	dimV := makeDim(1, 0, -1)
	dimE := makeDim(2, 1, -2)
	dimP := makeDim(1, 1, -1)

	// Differentiate KE = (1/2) * m * v^2 with respect to v.
	// At m = 2 [kg], v = 3 [m/s]: KE = 9 [J], d(KE)/dv = m*v = 6 [kg*m/s].
	half := DualConst(0.5, dim.Dimensionless(), dimV)
	m := DualConst(2.0, dimM, dimV)
	v := DualVar(3.0, dimV)

	v2, err := v.PowRat(big.NewRat(2, 1))
	if err != nil {
		t.Fatalf("v^2 failed: %v", err)
	}
	hm, err := half.Mul(m)
	if err != nil {
		t.Fatalf("0.5*m failed: %v", err)
	}
	ke, err := hm.Mul(v2)
	if err != nil {
		t.Fatalf("0.5*m*v^2 failed: %v", err)
	}
	if math.Abs(ke.Val-9.0) > 1e-12 || math.Abs(ke.Deriv-6.0) > 1e-12 {
		t.Fatalf("KE dual = (%g, %g), want (9, 6)", ke.Val, ke.Deriv)
	}
	if !ke.DimVal.Equal(dimE) {
		t.Errorf("KE DimVal = %s, want %s", ke.DimVal, dimE)
	}
	if !ke.DimDeriv().Equal(dimP) {
		t.Errorf("d(KE)/dv DimDeriv = %s, want %s", ke.DimDeriv(), dimP)
	}

	// Reject sin(1 [m]).
	if _, err := DualVar(1.0, dimL).Sin(); err == nil {
		t.Errorf("expected error for sin(1[m])")
	}
	if _, err := DualVar(1.0, dimL).Cos(); err == nil {
		t.Errorf("expected error for cos(1[m])")
	}
	if _, err := DualVar(1.0, dimL).Exp(); err == nil {
		t.Errorf("expected error for exp(1[m])")
	}
	if _, err := DualVar(1.0, dimL).Ln(); err == nil {
		t.Errorf("expected error for ln(1[m])")
	}

	// Reject mismatched dims on + and -.
	if _, err := DualVar(1.0, dimL).Add(DualConst(2.0, dimM, dimL)); err == nil {
		t.Errorf("expected error for adding L and M")
	}
	if _, err := DualVar(1.0, dimL).Sub(DualConst(2.0, dimM, dimL)); err == nil {
		t.Errorf("expected error for subtracting M from L")
	}
	// Reject mismatched seed dims.
	if _, err := DualVar(1.0, dimL).Mul(DualVar(2.0, dimM)); err == nil {
		t.Errorf("expected error for mismatched seed dimensions")
	}

	// Dimensionless DualIV check for x^2 - 2 at x = [1.4, 1.5].
	ivX := &num.Interval{
		Lo:   newF(128, big.ToNegativeInf).SetFloat64(1.4),
		Hi:   newF(128, big.ToPositiveInf).SetFloat64(1.5),
		Prec: 128,
	}
	dx := DualIV{Val: ivX, Deriv: ivFromInt(1, 128), DimVal: dim.Dimensionless(), DimSeed: dim.Dimensionless()}
	dx2, err := dx.Mul(dx)
	if err != nil {
		t.Fatalf("DualIV.Mul failed: %v", err)
	}
	c2 := DualIV{Val: ivFromInt(2, 128), Deriv: ivFromInt(0, 128), DimVal: dim.Dimensionless(), DimSeed: dim.Dimensionless()}
	res, err := dx2.Sub(c2)
	if err != nil {
		t.Fatalf("DualIV.Sub failed: %v", err)
	}
	if res.Val.Lo.Sign() >= 0 || res.Val.Hi.Sign() <= 0 {
		t.Errorf("expected x^2-2 on [1.4,1.5] to bracket 0, got [%s,%s]", res.Val.Lo.Text('g', 8), res.Val.Hi.Text('g', 8))
	}
	dLo, _ := res.Deriv.Lo.Float64()
	dHi, _ := res.Deriv.Hi.Float64()
	if dLo > 2.8+1e-12 || dHi < 3.0-1e-12 {
		t.Errorf("expected deriv 2x in [2.8,3.0], got [%g,%g]", dLo, dHi)
	}
}

func TestCentralForceMechanics(t *testing.T) {
	// L = 1/2 * m * (rd^2 + r^2 * phid^2) + k/r
	L := mustParse(t, "1/2 * m * (rd^2 + r^2 * phid^2) + k/r")
	qs := []string{"r", "phi"}
	qds := []string{"rd", "phid"}
	ps := []string{"p_r", "p_phi"}

	// Euler-Lagrange equations:
	//   m*rdd - m*r*phid^2 + k/r^2 = 0
	//   m*r^2*phidd + 2*m*r*rd*phid = 0
	el, err := EulerLagrange(L, qs, qds)
	if err != nil {
		t.Fatalf("EulerLagrange failed: %v", err)
	}
	if len(el) != 2 {
		t.Fatalf("expected 2 E-L equations, got %d", len(el))
	}
	if ok, res, w, err := PolyEq(el[0], mustParse(t, "m*rdd - m*r*phid^2 + k/r^2")); err != nil || !ok {
		t.Errorf("EL[r] = %s (residual=%s, w=%v, err=%v)", el[0], res, w, err)
	}
	if ok, res, w, err := PolyEq(el[1], mustParse(t, "m*r^2*phidd + 2*m*r*rd*phid")); err != nil || !ok {
		t.Errorf("EL[phi] = %s (residual=%s, w=%v, err=%v)", el[1], res, w, err)
	}

	// Legendre transform -> H = p_r^2/(2*m) + p_phi^2/(2*m*r^2) - k/r
	H, err := Legendre(L, qs, qds, ps)
	if err != nil {
		t.Fatalf("Legendre failed: %v", err)
	}
	wantH := mustParse(t, "p_r^2/(2*m) + p_phi^2/(2*m*r^2) - k/r")
	if ok, res, w, err := PolyEq(H, wantH); err != nil || !ok {
		t.Fatalf("Legendre H = %s, want %s (res=%s, w=%v, err=%v)", H, wantH, res, w, err)
	}

	// Hamilton's equations
	qd, pd, err := HamiltonEqs(H, qs, ps)
	if err != nil {
		t.Fatalf("HamiltonEqs failed: %v", err)
	}
	if ok, res, _, err := PolyEq(qd[0], mustParse(t, "p_r/m")); err != nil || !ok {
		t.Errorf("rdot = %s (res=%s, err=%v), want p_r/m", qd[0], res, err)
	}
	if ok, res, _, err := PolyEq(qd[1], mustParse(t, "p_phi/(m*r^2)")); err != nil || !ok {
		t.Errorf("phidot = %s (res=%s, err=%v), want p_phi/(m*r^2)", qd[1], res, err)
	}
	if ok, res, _, err := PolyEq(pd[0], mustParse(t, "p_phi^2/(m*r^3) - k/r^2")); err != nil || !ok {
		t.Errorf("p_r_dot = %s (res=%s, err=%v), want p_phi^2/(m*r^3) - k/r^2", pd[0], res, err)
	}
	if ok, res, _, err := PolyEq(pd[1], ConstInt(0)); err != nil || !ok {
		t.Errorf("p_phi_dot = %s (res=%s, err=%v), want 0", pd[1], res, err)
	}

	// {H, p_phi} == 0 (angular momentum conserved!)
	pbPhi, err := Poisson(H, Var("p_phi"), qs, ps)
	if err != nil {
		t.Fatalf("Poisson(H, p_phi) failed: %v", err)
	}
	if ok, res, w, err := PolyEq(pbPhi, ConstInt(0)); err != nil || !ok {
		t.Fatalf("{H, p_phi} = %s (res=%s, w=%v, err=%v), want 0", pbPhi, res, w, err)
	}
	conserved, res, w, err := CheckConserved(H, Var("p_phi"), qs, ps)
	if err != nil || !conserved || w != nil {
		t.Fatalf("CheckConserved(H, p_phi) = (%v, %s, %v, %v), want true", conserved, res, w, err)
	}

	// {H, p_r} != 0 (radial momentum NOT conserved, with valid witness!)
	pbR, err := Poisson(H, Var("p_r"), qs, ps)
	if err != nil {
		t.Fatalf("Poisson(H, p_r) failed: %v", err)
	}
	proved, resR, wR, err := PolyEq(pbR, ConstInt(0))
	if err != nil || proved || wR == nil {
		t.Fatalf("{H, p_r} == 0 should be refuted with witness; got proved=%v res=%s w=%v err=%v", proved, resR, wR, err)
	}
	val, err := EvalRat(resR, wR)
	if err != nil || val.Sign() == 0 {
		t.Fatalf("witness %v does not refute {H, p_r} = %s (val=%v, err=%v)", wR, resR, val, err)
	}
	conservedR, _, wCR, err := CheckConserved(H, Var("p_r"), qs, ps)
	if err != nil || conservedR || wCR == nil {
		t.Fatalf("CheckConserved(H, p_r) should be false with witness; got %v, %v, %v", conservedR, wCR, err)
	}
}

func TestLegendreCoupledAndRejections(t *testing.T) {
	// Coupled quadratic mass matrix (exercises multi-step Bareiss elimination):
	// L = (1/2)*(2*q1d^2 + 2*q1d*q2d + 3*q2d^2) - (q1^2 + q2^2)
	// M = [[2, 1], [1, 3]], det = 5, M^-1 = (1/5)*[[3, -1], [-1, 2]]
	L := mustParse(t, "(1/2)*(2*q1d^2 + 2*q1d*q2d + 3*q2d^2) - (q1^2 + q2^2)")
	H, err := Legendre(L, []string{"q1", "q2"}, []string{"q1d", "q2d"}, []string{"p1", "p2"})
	if err != nil {
		t.Fatalf("coupled Legendre failed: %v", err)
	}
	wantH := mustParse(t, "(3*p1^2 - 2*p1*p2 + 2*p2^2)/10 + q1^2 + q2^2")
	if ok, res, w, err := PolyEq(H, wantH); err != nil || !ok {
		t.Fatalf("coupled H = %s, want %s (res=%s, w=%v, err=%v)", H, wantH, res, w, err)
	}

	// Non-quadratic Lagrangian MUST fail cleanly.
	if _, err := Legendre(mustParse(t, "m*qd^3"), []string{"q"}, []string{"qd"}, []string{"p"}); err == nil {
		t.Errorf("expected error for cubic-in-qd Lagrangian")
	}
	if _, err := Legendre(mustParse(t, "m*sin(qd)"), []string{"q"}, []string{"qd"}, []string{"p"}); err == nil {
		t.Errorf("expected error for non-polynomial velocity Lagrangian")
	}
	// Singular mass matrix MUST fail cleanly.
	if _, err := Legendre(mustParse(t, "(1/2)*m*(q1d + q2d)^2"), []string{"q1", "q2"}, []string{"q1d", "q2d"}, []string{"p1", "p2"}); err == nil {
		t.Errorf("expected error for singular mass matrix")
	}
	// Ensure message mentions singular or quadratic appropriately.
	if _, err := Legendre(mustParse(t, "q1*q2"), []string{"q1"}, []string{"q1d"}, []string{"p1"}); err == nil || !strings.Contains(err.Error(), "singular") {
		t.Errorf("expected singular error for velocity-independent L, got %v", err)
	}

	// Double-check CheckConserved with magnetic/linear-in-qd term:
	// L = (1/2)*m*qd^2 + a*qd - k*q^2/2 -> p = m*qd + a -> H = (p - a)^2/(2*m) + k*q^2/2
	Llin := mustParse(t, "(1/2)*m*qd^2 + a*qd - (1/2)*k*q^2")
	Hlin, err := Legendre(Llin, []string{"q"}, []string{"qd"}, []string{"p"})
	if err != nil {
		t.Fatalf("linear-term Legendre failed: %v", err)
	}
	if ok, res, _, err := PolyEq(Hlin, mustParse(t, "(p - a)^2/(2*m) + (1/2)*k*q^2")); err != nil || !ok {
		t.Errorf("linear-term H = %s, res=%s, err=%v", Hlin, res, err)
	}
}

func TestMechanicsRejectDuplicateOrOverlappingCoords(t *testing.T) {
	q, qd, p := Var("q"), Var("qd"), Var("p")
	L := Sub(Pow(qd, ConstInt(2)), Pow(q, ConstInt(2)))
	H := Add(Pow(p, ConstInt(2)), Pow(q, ConstInt(2)))

	if _, err := Poisson(q, p, []string{"q", "q"}, []string{"p", "p"}); err == nil {
		t.Error("expected Poisson to reject duplicate coords")
	}
	if _, err := Poisson(q, p, []string{"q"}, []string{"q"}); err == nil {
		t.Error("expected Poisson to reject overlapping q/p")
	}
	if _, err := EulerLagrange(L, []string{"q", "q"}, []string{"qd", "qd"}); err == nil {
		t.Error("expected EulerLagrange to reject duplicate coords")
	}
	if _, err := EulerLagrange(L, []string{"q"}, []string{"q"}); err == nil {
		t.Error("expected EulerLagrange to reject overlapping q/qd")
	}
	if _, _, err := HamiltonEqs(H, []string{"q", "q"}, []string{"p", "p"}); err == nil {
		t.Error("expected HamiltonEqs to reject duplicate coords")
	}
	if _, _, err := HamiltonEqs(H, []string{"q"}, []string{"q"}); err == nil {
		t.Error("expected HamiltonEqs to reject overlapping q/p")
	}
}

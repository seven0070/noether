package kernel

import (
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/num"
	"noether/internal/sat/rup"
)

func assertErrCode(t *testing.T, err error, wantCode string) {
	t.Helper()
	if err == nil {
		t.Fatalf("expected error %s, got nil", wantCode)
	}
	if !strings.Contains(err.Error(), wantCode) {
		t.Fatalf("expected error code %s, got: %v", wantCode, err)
	}
}

func TestStatusHelpers(t *testing.T) {
	for _, s := range []Status{StatusProved, StatusRefuted, StatusCertified, StatusBounded, StatusChecked, StatusUnknown} {
		if !ValidStatus(s) {
			t.Errorf("ValidStatus(%q) = false, want true", s)
		}
	}
	if ValidStatus("BOGUS") {
		t.Error("ValidStatus(BOGUS) = true, want false")
	}
	if !StatusProved.IsStrong() || !StatusRefuted.IsStrong() || !StatusCertified.IsStrong() {
		t.Error("PROVED, REFUTED, CERTIFIED must be strong")
	}
	if StatusBounded.IsStrong() || StatusChecked.IsStrong() || StatusUnknown.IsStrong() {
		t.Error("BOUNDED, CHECKED, UNKNOWN must not be strong")
	}
	cases := []struct {
		a, b, want Status
	}{
		{StatusProved, StatusProved, StatusProved},
		{StatusProved, StatusCertified, StatusCertified},
		{StatusCertified, StatusBounded, StatusBounded},
		{StatusBounded, StatusChecked, StatusChecked},
		{StatusProved, StatusRefuted, StatusRefuted},
		{StatusChecked, StatusRefuted, StatusRefuted},
		{StatusRefuted, StatusUnknown, StatusUnknown},
		{StatusProved, StatusUnknown, StatusUnknown},
		{StatusProved, Status("INVALID"), StatusUnknown},
	}
	for _, tc := range cases {
		if got := tc.a.Combine(tc.b); got != tc.want {
			t.Errorf("%s.Combine(%s) = %s, want %s", tc.a, tc.b, got, tc.want)
		}
	}
}

func TestReflSymTransCong(t *testing.T) {
	sp := diag.Span{File: "test.noe", Line: 1, Col: 1, EndCol: 5}
	reflAB, _ := NewObligation("r1", sp, StatusProved, RuleRefl, "x == x", ReflEvidence{Expr: "x"})
	if err := VerifyObligation(&reflAB); err != nil {
		t.Fatalf("valid Refl failed: %v", err)
	}
	badRefl, _ := NewObligation("r1b", sp, StatusProved, RuleRefl, "x == y", ReflEvidence{Expr: "x"})
	assertErrCode(t, VerifyObligation(&badRefl), "E_CERT_INVALID")

	pAB, _ := NewObligation("p1", sp, StatusProved, RulePolyEq, "(x+1)^2 == x^2 + 2*x + 1", PolyEqEvidence{LHS: "(x+1)^2", RHS: "x^2 + 2*x + 1"})
	symO, _ := NewObligation("s1", sp, StatusProved, RuleSym, "x^2 + 2*x + 1 == (x+1)^2", SymEvidence{}, pAB)
	if err := VerifyObligation(&symO); err != nil {
		t.Fatalf("valid Sym failed: %v", err)
	}
	blankSym, _ := NewObligation("s1b", sp, StatusProved, RuleSym, "", SymEvidence{}, pAB)
	assertErrCode(t, VerifyObligation(&blankSym), "E_CERT_INVALID")
	badPrem, _ := NewObligation("bp", sp, StatusBounded, RuleBoundedForall, "x >= 0", BoundedForallEvidence{Var: "x", Lo: "0", Hi: "2", Expr: "x >= 0", Limit: 10})
	badSym, _ := NewObligation("s2", sp, StatusProved, RuleSym, "0 == 0", SymEvidence{}, badPrem)
	assertErrCode(t, VerifyObligation(&badSym), "E_CERT_PROMOTION_FORBIDDEN")

	// Trans
	t1, _ := NewObligation("t1", sp, StatusProved, RulePolyEq, "x^2 - 1 == (x-1)*(x+1)", PolyEqEvidence{LHS: "x^2 - 1", RHS: "(x-1)*(x+1)"})
	t2, _ := NewObligation("t2", sp, StatusProved, RulePolyEq, "(x-1)*(x+1) == x*x - 1", PolyEqEvidence{LHS: "(x-1)*(x+1)", RHS: "x*x - 1"})
	trans, _ := NewObligation("tr", sp, StatusProved, RuleTrans, "x^2 - 1 == x*x - 1", TransEvidence{}, t1, t2)
	if err := VerifyObligation(&trans); err != nil {
		t.Fatalf("valid Trans failed: %v", err)
	}
	tMismatch, _ := NewObligation("t3", sp, StatusProved, RulePolyEq, "1 == 1", PolyEqEvidence{LHS: "1", RHS: "1"})
	badTrans, _ := NewObligation("trb", sp, StatusProved, RuleTrans, "x^2 - 1 == x*x - 1", TransEvidence{}, t1, tMismatch)
	assertErrCode(t, VerifyObligation(&badTrans), "E_CERT_INVALID")

	// Cong
	cong, _ := NewObligation("cg", sp, StatusProved, RuleCong, "f((x+1)^2) == f(x^2 + 2*x + 1)", CongEvidence{Op: "f"}, pAB)
	if err := VerifyObligation(&cong); err != nil {
		t.Fatalf("valid Cong failed: %v", err)
	}
	badCongGoal, _ := NewObligation("cgb2", sp, StatusProved, RuleCong, "1 == 2", CongEvidence{Op: "f"}, pAB)
	assertErrCode(t, VerifyObligation(&badCongGoal), "E_CERT_INVALID")
	badCong, _ := NewObligation("cgb", sp, StatusProved, RuleCong, "f(x) == f(y)", CongEvidence{Op: "f"}, badPrem)
	assertErrCode(t, VerifyObligation(&badCong), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestPolyEq(t *testing.T) {
	sp := diag.Span{File: "poly.noe", Line: 1, Col: 1}
	// Positive polynomial identity.
	ok, _ := NewObligation("p1", sp, StatusProved, RulePolyEq, "(x+y)^2 == x^2+2*x*y+y^2",
		PolyEqEvidence{LHS: "(x+y)^2", RHS: "x^2 + 2*x*y + y^2"})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("PolyEq positive failed: %v", err)
	}
	// Positive rational function identity (cross-multiply).
	okRat, _ := NewObligation("p2", sp, StatusProved, RulePolyEq, "(x^2-1)/(x-1) == x+1",
		PolyEqEvidence{LHS: "(x^2 - 1) / (x - 1)", RHS: "x + 1"})
	if err := VerifyObligation(&okRat); err != nil {
		t.Fatalf("PolyEq rational identity failed: %v", err)
	}
	// Negative: false identity claimed PROVED.
	bad, _ := NewObligation("p3", sp, StatusProved, RulePolyEq, "x^2 + 1 == x^2",
		PolyEqEvidence{LHS: "x^2 + 1", RHS: "x^2"})
	assertErrCode(t, VerifyObligation(&bad), "E_CERT_INVALID")

	// Positive REFUTED with witness.
	ref, _ := NewObligation("p4", sp, StatusRefuted, RulePolyEq, "x^2 == 2*x",
		PolyEqEvidence{LHS: "x^2", RHS: "2*x", Witness: map[string]string{"x": "3"}})
	if err := VerifyObligation(&ref); err != nil {
		t.Fatalf("PolyEq refuted witness failed: %v", err)
	}
	// Negative REFUTED with witness that actually satisfies equality.
	badRef, _ := NewObligation("p5", sp, StatusRefuted, RulePolyEq, "x^2 == 2*x",
		PolyEqEvidence{LHS: "x^2", RHS: "2*x", Witness: map[string]string{"x": "2"}})
	assertErrCode(t, VerifyObligation(&badRef), "E_CERT_INVALID")
}

func TestLinArithFarkasAndWitness(t *testing.T) {
	sp := diag.Span{File: "lra.noe", Line: 1, Col: 1}
	// Infeasible system: x <= -1 and -x <= -2 (i.e. x >= 2).
	// y = [1, 1] >= 0, y^T A = [0], y^T b = -3 < 0.
	ok, _ := NewObligation("l1", sp, StatusProved, RuleLinArith, "x<=-1 && x>=2 => false", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"-1", "-2"},
		FarkasY: []string{"1", "1"},
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid Farkas failed: %v", err)
	}
	// Strict row with y^T b == 0: x <= 0 and -x < 0 (i.e. x > 0).
	okStrict, _ := NewObligation("l2", sp, StatusProved, RuleLinArith, "x<=0 && x>0 => false", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"0", "0"},
		Strict:  []bool{false, true},
		FarkasY: []string{"1", "1"},
	})
	if err := VerifyObligation(&okStrict); err != nil {
		t.Fatalf("valid strict Farkas failed: %v", err)
	}
	// Negative: negative Farkas weight.
	negY, _ := NewObligation("l3", sp, StatusProved, RuleLinArith, "bad", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"-1", "-2"},
		FarkasY: []string{"-1", "-1"},
	})
	assertErrCode(t, VerifyObligation(&negY), "E_CERT_INVALID")
	// Negative: y^T A != 0.
	badYTA, _ := NewObligation("l4", sp, StatusProved, RuleLinArith, "bad", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"-1", "-2"},
		FarkasY: []string{"2", "1"},
	})
	assertErrCode(t, VerifyObligation(&badYTA), "E_CERT_INVALID")
	// Negative: y^T b == 0 without strict row.
	noStrict, _ := NewObligation("l5", sp, StatusProved, RuleLinArith, "bad", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"0", "0"},
		FarkasY: []string{"1", "1"},
	})
	assertErrCode(t, VerifyObligation(&noStrict), "E_CERT_INVALID")

	// Feasible witness (REFUTED unsatisfiability).
	feas, _ := NewObligation("l6", sp, StatusRefuted, RuleLinArith, "feas", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"5", "-2"},
		Witness: []string{"3"},
	})
	if err := VerifyObligation(&feas); err != nil {
		t.Fatalf("valid feasible witness failed: %v", err)
	}
	badFeas, _ := NewObligation("l7", sp, StatusRefuted, RuleLinArith, "bad feas", LinArithEvidence{
		A:       [][]string{{"1"}, {"-1"}},
		B:       []string{"5", "-2"},
		Witness: []string{"1"},
	})
	assertErrCode(t, VerifyObligation(&badFeas), "E_CERT_INVALID")
}

func TestIntervalBound(t *testing.T) {
	sp := diag.Span{File: "iv.noe", Line: 1, Col: 1}
	// Prove x^2 + 1 >= 1 on [-2, 2] split into [-2, 0] and [0, 2] (gap-free!).
	ok, _ := NewObligation("i1", sp, StatusCertified, RuleIntervalBound, "x^2 + 1 >= 0", IntervalBoundEvidence{
		Expr: "x^2 + 1",
		Vars: []string{"x"},
		Op:   ">=",
		Boxes: []IntervalBox{
			{Bounds: map[string][2]string{"x": {"-2", "0"}}},
			{Bounds: map[string][2]string{"x": {"0", "2"}}},
		},
		Prec: 128,
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid IntervalBound failed: %v", err)
	}
	// Quintic root sign change on [1.167, 1.168]: f(x) = x^5 - x - 1.
	quinticPos, _ := NewObligation("i1q", sp, StatusCertified, RuleIntervalBound, "1.168^5 - 1.168 - 1 > 0", IntervalBoundEvidence{
		Expr:  "x^5 - x - 1",
		Vars:  []string{"x"},
		Op:    ">",
		Boxes: []IntervalBox{{Bounds: map[string][2]string{"x": {"1.168", "1.168"}}}},
	})
	if err := VerifyObligation(&quinticPos); err != nil {
		t.Fatalf("quintic positive bound failed: %v", err)
	}
	// Transcendental check: exp(0) - 1 == 0? No, exp(1) > 2.7.
	expOk, _ := NewObligation("i1e", sp, StatusCertified, RuleIntervalBound, "exp(1) - 27/10 > 0", IntervalBoundEvidence{
		Expr:  "exp(x) - 27/10",
		Vars:  []string{"x"},
		Op:    ">",
		Boxes: []IntervalBox{{Bounds: map[string][2]string{"x": {"1", "1"}}}},
	})
	if err := VerifyObligation(&expOk); err != nil {
		t.Fatalf("exp bound failed: %v", err)
	}
	// Negative: gap in boxes [-2, -1] and [0, 2].
	gapped, _ := NewObligation("i2", sp, StatusCertified, RuleIntervalBound, "x^2 >= 0", IntervalBoundEvidence{
		Expr: "x^2",
		Vars: []string{"x"},
		Op:   ">=",
		Boxes: []IntervalBox{
			{Bounds: map[string][2]string{"x": {"-2", "-1"}}},
			{Bounds: map[string][2]string{"x": {"0", "2"}}},
		},
	})
	assertErrCode(t, VerifyObligation(&gapped), "E_CERT_INVALID")

	// Negative: IntervalBound promoted to PROVED.
	promo, _ := NewObligation("i3", sp, StatusProved, RuleIntervalBound, "x^2 + 1 >= 0", IntervalBoundEvidence{
		Expr:  "x^2 + 1",
		Vars:  []string{"x"},
		Op:    ">=",
		Boxes: []IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
	})
	assertErrCode(t, VerifyObligation(&promo), "E_CERT_PROMOTION_FORBIDDEN")

	// Positive REFUTED with point witness.
	ref, _ := NewObligation("i4", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0", IntervalBoundEvidence{
		Expr:    "x^2 - 1",
		Vars:    []string{"x"},
		Op:      ">=",
		Witness: map[string]string{"x": "1/2"},
	})
	if err := VerifyObligation(&ref); err != nil {
		t.Fatalf("valid IntervalBound refute failed: %v", err)
	}
}

func TestSatUnsatRupAndSatModel(t *testing.T) {
	sp := diag.Span{File: "sat.noe", Line: 1, Col: 1}
	// UNSAT CNF: (x0) & (~x0)
	// lit(0,false)=0, lit(0,true)=1
	orig := []rup.Clause{{0}, {1}}
	trace := []rup.Clause{{}} // empty clause is immediately RUP
	ok, _ := NewObligation("s1", sp, StatusRefuted, RuleSatUnsatRup, "x0 && !x0", SatUnsatRupEvidence{
		NumVars: 1,
		Clauses: orig,
		Trace:   trace,
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid SatUnsatRup failed: %v", err)
	}
	// Non-trivial 2-var UNSAT: (x0|x1) & (~x0|x1) & (x0|~x1) & (~x0|~x1)
	// x0=0, ~x0=1, x1=2, ~x1=3
	orig2 := []rup.Clause{{0, 2}, {1, 2}, {0, 3}, {1, 3}}
	trace2 := []rup.Clause{{2}, {}}
	ok2, _ := NewObligation("s2", sp, StatusProved, RuleSatUnsatRup, "tautology", SatUnsatRupEvidence{
		NumVars: 2,
		Clauses: orig2,
		Trace:   trace2,
	})
	if err := VerifyObligation(&ok2); err != nil {
		t.Fatalf("valid 2-var SatUnsatRup failed: %v", err)
	}
	// Tampered RUP trace: deleted intermediate clause.
	tampered, _ := NewObligation("s3", sp, StatusRefuted, RuleSatUnsatRup, "bad", SatUnsatRupEvidence{
		NumVars: 2,
		Clauses: orig2,
		Trace:   []rup.Clause{{}},
	})
	assertErrCode(t, VerifyObligation(&tampered), "E_CERT_INVALID")

	// SatModel positive & negative.
	satOk, _ := NewObligation("m1", sp, StatusProved, RuleSatModel, "x0 || x1", SatModelEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{0, 2}, {1, 3}},
		Model:   []bool{true, false},
	})
	if err := VerifyObligation(&satOk); err != nil {
		t.Fatalf("valid SatModel failed: %v", err)
	}
	satBad, _ := NewObligation("m2", sp, StatusProved, RuleSatModel, "x0 || x1", SatModelEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{0, 2}, {1, 3}},
		Model:   []bool{false, false},
	})
	assertErrCode(t, VerifyObligation(&satBad), "E_CERT_INVALID")
}

func TestBoundedForall(t *testing.T) {
	sp := diag.Span{File: "b.noe", Line: 1, Col: 1}
	ok, _ := NewObligation("b1", sp, StatusBounded, RuleBoundedForall, "forall n in 0..20: n*n >= n", BoundedForallEvidence{
		Var:   "n",
		Lo:    "0",
		Hi:    "20",
		Expr:  "n*n >= n",
		Limit: 100,
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid BoundedForall failed: %v", err)
	}
	// MUST reject BoundedForall promoted to PROVED!
	promo, _ := NewObligation("b2", sp, StatusProved, RuleBoundedForall, "forall n in 0..20: n*n >= n", BoundedForallEvidence{
		Var:   "n",
		Lo:    "0",
		Hi:    "20",
		Expr:  "n*n >= n",
		Limit: 100,
	})
	assertErrCode(t, VerifyObligation(&promo), "E_CERT_PROMOTION_FORBIDDEN")

	// Falsified predicate inside range.
	fals, _ := NewObligation("b3", sp, StatusBounded, RuleBoundedForall, "forall n in 0..5: n < 4", BoundedForallEvidence{
		Var:   "n",
		Lo:    "0",
		Hi:    "5",
		Expr:  "n < 4",
		Limit: 10,
	})
	assertErrCode(t, VerifyObligation(&fals), "E_CERT_INVALID")

	// Valid REFUTED with counterexample.
	ref, _ := NewObligation("b4", sp, StatusRefuted, RuleBoundedForall, "forall n in 0..5: n < 4", BoundedForallEvidence{
		Var:            "n",
		Lo:             "0",
		Hi:             "5",
		Expr:           "n < 4",
		Limit:          10,
		Counterexample: "4",
	})
	if err := VerifyObligation(&ref); err != nil {
		t.Fatalf("valid BoundedForall refute failed: %v", err)
	}
}

func TestInduction1D(t *testing.T) {
	sp := diag.Span{File: "ind.noe", Line: 1, Col: 1}
	base, _ := NewObligation("base", sp, StatusProved, RulePolyEq, "P(0)", PolyEqEvidence{LHS: "0", RHS: "0"})
	step, _ := NewObligation("step", sp, StatusProved, RulePolyEq, "P(k)=>P(k+1)", PolyEqEvidence{LHS: "(k+1)^2", RHS: "k^2 + 2*k + 1"})
	ok, _ := NewObligation("ind1", sp, StatusProved, RuleInduction1D, "forall n: P(n)", Induction1DEvidence{
		BaseGoal: "P(0)",
		StepGoal: "P(k)=>P(k+1)",
	}, base, step)
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid Induction1D failed: %v", err)
	}
	// Reject BOUNDED premise!
	bndBase, _ := NewObligation("bbase", sp, StatusBounded, RuleBoundedForall, "P(0)", BoundedForallEvidence{
		Var: "n", Lo: "0", Hi: "0", Expr: "n == 0", Limit: 10,
	})
	bad, _ := NewObligation("ind2", sp, StatusProved, RuleInduction1D, "forall n: P(n)", Induction1DEvidence{
		BaseGoal: "P(0)",
		StepGoal: "P(k)=>P(k+1)",
	}, bndBase, step)
	assertErrCode(t, VerifyObligation(&bad), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestPrimeCert(t *testing.T) {
	sp := diag.Span{File: "prime.noe", Line: 1, Col: 1}
	// Deterministic Miller-Rabin < 2^64.
	detOk, _ := NewObligation("pr1", sp, StatusProved, RulePrimeCert, "is_prime(1000000007)", PrimeCertEvidence{
		N:      "1000000007",
		Kind:   "det_mr",
		Status: "PROVED_PRIME",
	})
	if err := VerifyObligation(&detOk); err != nil {
		t.Fatalf("valid det_mr failed: %v", err)
	}
	// Reject composite claimed prime.
	detComp, _ := NewObligation("pr2", sp, StatusProved, RulePrimeCert, "is_prime(1000000009)", PrimeCertEvidence{
		N:      "1000000005",
		Kind:   "det_mr",
		Status: "PROVED_PRIME",
	})
	assertErrCode(t, VerifyObligation(&detComp), "E_CERT_INVALID")

	// Reject BPSW promoted to PROVED!
	bpswPromo, _ := NewObligation("pr3", sp, StatusProved, RulePrimeCert, "is_prime(huge)", PrimeCertEvidence{
		N:      "170141183460469231731687303715884105727",
		Kind:   "bpsw",
		Status: "PROBABILISTIC_PRIME",
	})
	assertErrCode(t, VerifyObligation(&bpswPromo), "E_CERT_PROMOTION_FORBIDDEN")

	// Honest BPSW labeled UNKNOWN is accepted.
	bpswOk, _ := NewObligation("pr4", sp, StatusUnknown, RulePrimeCert, "is_prime(huge)", PrimeCertEvidence{
		N:      "170141183460469231731687303715884105727",
		Kind:   "bpsw",
		Status: "PROBABILISTIC_PRIME",
	})
	if err := VerifyObligation(&bpswOk); err != nil {
		t.Fatalf("honest bpsw UNKNOWN failed: %v", err)
	}

	// Pratt certificate for 101: 101-1 = 100 = 2^2 * 5^2, primitive root g = 2.
	prattRaw, _ := json.Marshal(PrattCert{
		N: "101",
		G: "2",
		Factors: []PrattFactor{
			{P: "2"},
			{P: "5", Cert: &PrattCert{N: "5", G: "2", Factors: []PrattFactor{{P: "2"}}}},
		},
	})
	prattOk, _ := NewObligation("pr5", sp, StatusProved, RulePrimeCert, "pratt(101)", PrimeCertEvidence{
		N:      "101",
		Kind:   "pratt",
		Status: "PROVED_PRIME",
		Cert:   prattRaw,
	})
	if err := VerifyObligation(&prattOk); err != nil {
		t.Fatalf("valid Pratt(101) failed: %v", err)
	}

	// Pocklington certificate for 101: F = 5^2 = 25, F^2 = 625 > 101, a = 2.
	pockRaw, _ := json.Marshal(PocklingtonCert{
		N:       "101",
		A:       "2",
		Factors: []PocklingtonFactor{{P: "5", Exp: 2}},
	})
	pockOk, _ := NewObligation("pr6", sp, StatusProved, RulePrimeCert, "pocklington(101)", PrimeCertEvidence{
		N:      "101",
		Kind:   "pocklington",
		Status: "PROVED_PRIME",
		Cert:   pockRaw,
	})
	if err := VerifyObligation(&pockOk); err != nil {
		t.Fatalf("valid Pocklington(101) failed: %v", err)
	}

	// Composite witness.
	compRaw, _ := json.Marshal(CompositeCert{Factor: "7"})
	compOk, _ := NewObligation("pr7", sp, StatusRefuted, RulePrimeCert, "prime(91)", PrimeCertEvidence{
		N:      "91",
		Kind:   "composite",
		Status: "COMPOSITE",
		Cert:   compRaw,
	})
	if err := VerifyObligation(&compOk); err != nil {
		t.Fatalf("valid composite(91) failed: %v", err)
	}

	// det_mr above Sorenson-Webster bound must be rejected!
	huge := new(big.Int).Add(detMRBound, big.NewInt(100))
	detTooBig, _ := NewObligation("pr8", sp, StatusProved, RulePrimeCert, "too big", PrimeCertEvidence{
		N:      huge.String(),
		Kind:   "det_mr",
		Status: "PROVED_PRIME",
	})
	assertErrCode(t, VerifyObligation(&detTooBig), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestSOS(t *testing.T) {
	sp := diag.Span{File: "sos.noe", Line: 1, Col: 1}
	// Demo 2: x^4 - x^3 + x^2 - x + 1 = (x^2 - x/2)^2 + 3/4*(x - 2/3)^2 + 2/3 >= 2/3.
	ok, _ := NewObligation("sos1", sp, StatusProved, RuleSOS, "x^4 - x^3 + x^2 - x + 1 >= 2/3", SOSEvidence{
		Poly:       "x^4 - x^3 + x^2 - x + 1",
		LowerBound: "2/3",
		Vars:       []string{"x"},
		Terms: []SOSTerm{
			{Coeff: "1", Poly: "x^2 - x/2"},
			{Coeff: "3/4", Poly: "x - 2/3"},
		},
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid Demo 2 SOS failed: %v", err)
	}
	// Negative: negative coefficient.
	negCoeff, _ := NewObligation("sos2", sp, StatusProved, RuleSOS, "bad", SOSEvidence{
		Poly:       "x^2 - 1",
		LowerBound: "0",
		Terms: []SOSTerm{
			{Coeff: "1", Poly: "x"},
			{Coeff: "-1", Poly: "1"},
		},
	})
	assertErrCode(t, VerifyObligation(&negCoeff), "E_CERT_INVALID")

	// Negative: wrong polynomial identity.
	wrongPoly, _ := NewObligation("sos3", sp, StatusProved, RuleSOS, "bad", SOSEvidence{
		Poly:       "x^4 - x^3 + x^2 - x + 1",
		LowerBound: "1",
		Terms: []SOSTerm{
			{Coeff: "1", Poly: "x^2 - x/2"},
			{Coeff: "3/4", Poly: "x - 2/3"},
		},
	})
	assertErrCode(t, VerifyObligation(&wrongPoly), "E_CERT_INVALID")
}

func TestBuckinghamPi(t *testing.T) {
	sp := diag.Span{File: "pi.noe", Line: 1, Col: 1}
	// Pendulum: T [T], g [L*T^-2], l [L] => T * g^(1/2) * l^(-1/2) = 1.
	ok, _ := NewObligation("bp1", sp, StatusProved, RuleBuckinghamPi, "pendulum", BuckinghamPiEvidence{
		Names:   []string{"T", "g", "l"},
		Dims:    []string{"T", "L*T^-2", "L"},
		Vectors: [][]string{{"1", "1/2", "-1/2"}},
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid BuckinghamPi failed: %v", err)
	}
	// Also test dense exponent tuple format.
	okTuple, _ := NewObligation("bp2", sp, StatusProved, RuleBuckinghamPi, "pendulum tuple", BuckinghamPiEvidence{
		Names:   []string{"T", "g", "l"},
		Dims:    []string{"0,0,1", "1,0,-2", "1,0,0"},
		Vectors: [][]string{{"2", "1", "-1"}},
	})
	if err := VerifyObligation(&okTuple); err != nil {
		t.Fatalf("valid BuckinghamPi tuple failed: %v", err)
	}
	// Negative: non-dimensionless vector.
	bad, _ := NewObligation("bp3", sp, StatusProved, RuleBuckinghamPi, "bad", BuckinghamPiEvidence{
		Names:   []string{"T", "g", "l"},
		Dims:    []string{"T", "L*T^-2", "L"},
		Vectors: [][]string{{"1", "1", "1"}},
	})
	assertErrCode(t, VerifyObligation(&bad), "E_CERT_INVALID")
}

func TestCheckedSimAndRuntimeCheck(t *testing.T) {
	sp := diag.Span{File: "sim.noe", Line: 1, Col: 1}
	simOk, _ := NewObligation("cs1", sp, StatusChecked, RuleCheckedSim, "kepler yoshida4", CheckedSimEvidence{
		Method: "yoshida4",
		Steps:  62832,
		MaxDH:  1e-7,
		Tol:    1e-3,
	})
	if err := VerifyObligation(&simOk); err != nil {
		t.Fatalf("valid CheckedSim failed: %v", err)
	}
	// MUST reject CheckedSim promoted to CERTIFIED or PROVED!
	simPromo, _ := NewObligation("cs2", sp, StatusCertified, RuleCheckedSim, "kepler", CheckedSimEvidence{
		Method: "yoshida4",
		Steps:  62832,
		MaxDH:  1e-7,
		Tol:    1e-3,
	})
	assertErrCode(t, VerifyObligation(&simPromo), "E_CERT_PROMOTION_FORBIDDEN")

	// Reject CHECKED when MaxDH > Tol!
	simDrift, _ := NewObligation("cs3", sp, StatusChecked, RuleCheckedSim, "euler", CheckedSimEvidence{
		Method: "euler",
		Steps:  1000,
		MaxDH:  2.5,
		Tol:    1e-3,
	})
	assertErrCode(t, VerifyObligation(&simDrift), "E_CERT_INVALID")

	// RuntimeCheck
	rcOk, _ := NewObligation("rc1", sp, StatusChecked, RuleRuntimeCheck, "x > 0", RuntimeCheckEvidence{Contract: "x > 0", Passed: true})
	if err := VerifyObligation(&rcOk); err != nil {
		t.Fatalf("valid RuntimeCheck failed: %v", err)
	}
	rcFail, _ := NewObligation("rc2", sp, StatusRefuted, RuleRuntimeCheck, "x > 0", RuntimeCheckEvidence{Contract: "x > 0", Passed: false})
	if err := VerifyObligation(&rcFail); err != nil {
		t.Fatalf("valid refuted RuntimeCheck failed: %v", err)
	}
	rcPromo, _ := NewObligation("rc3", sp, StatusProved, RuleRuntimeCheck, "x > 0", RuntimeCheckEvidence{Contract: "x > 0", Passed: true})
	assertErrCode(t, VerifyObligation(&rcPromo), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestCertDigestTamperAndJSONRoundTrip(t *testing.T) {
	sp := diag.Span{File: "demo.noe", Line: 1, Col: 1}
	o1, _ := NewObligation("o1", sp, StatusProved, RuleSOS, "x^4 - x^3 + x^2 - x + 1 >= 2/3", SOSEvidence{
		Poly:       "x^4 - x^3 + x^2 - x + 1",
		LowerBound: "2/3",
		Terms: []SOSTerm{
			{Coeff: "1", Poly: "x^2 - x/2"},
			{Coeff: "3/4", Poly: "x - 2/3"},
		},
	})
	o2, _ := NewObligation("o2", sp, StatusBounded, RuleBoundedForall, "forall n in 1..5: n >= 1", BoundedForallEvidence{
		Var: "n", Lo: "1", Hi: "5", Expr: "n >= 1", Limit: 100,
	})
	cert := FinalizeCert(strings.Repeat("a", 64), []Obligation{o1, o2})
	if cert.OverallStatus != StatusBounded {
		t.Fatalf("overall status = %s, want BOUNDED (must not promote!)", cert.OverallStatus)
	}
	if err := Verify(cert); err != nil {
		t.Fatalf("Verify(valid cert) failed: %v", err)
	}

	// JSON file round-trip.
	tmp := filepath.Join(t.TempDir(), "cert.json")
	if err := WriteJSON(tmp, cert); err != nil {
		t.Fatalf("WriteJSON failed: %v", err)
	}
	loaded, err := ReadJSON(tmp)
	if err != nil {
		t.Fatalf("ReadJSON failed: %v", err)
	}
	if err := Verify(loaded); err != nil {
		t.Fatalf("Verify(round-tripped cert) failed: %v", err)
	}

	// Tamper digest by modifying goal.
	tampered := *loaded
	tampered.Obligations = append([]Obligation(nil), loaded.Obligations...)
	tampered.Obligations[0].Goal = "tampered goal"
	assertErrCode(t, Verify(&tampered), "E_CERT_TAMPERED")

	// Tamper overall_status AND recompute digest -> promotion still caught!
	promo := *loaded
	promo.OverallStatus = StatusProved
	promo.KernelDigestSHA256 = ComputeDigest(&promo)
	assertErrCode(t, Verify(&promo), "E_CERT_PROMOTION_FORBIDDEN")

	// Unknown rule caught.
	unkObs := []Obligation{{ID: "u1", Span: sp, Status: StatusProved, Rule: Rule("MagicOracle"), Goal: "true"}}
	unkCert := FinalizeCert(strings.Repeat("a", 64), unkObs)
	assertErrCode(t, Verify(unkCert), "E_CERT_UNKNOWN_RULE")

	// Wrong schema caught.
	badSchema := *cert
	badSchema.Schema = "cert/v99"
	assertErrCode(t, Verify(&badSchema), "E_CERT_INVALID")

	// Verify file exists and uses cert/v1.
	raw, _ := os.ReadFile(tmp)
	if !strings.Contains(string(raw), `"schema": "cert/v1"`) {
		t.Fatalf("serialized JSON missing schema cert/v1:\n%s", string(raw))
	}
}

func TestCollatzSieveAndRange(t *testing.T) {
	sp := diag.Span{File: "collatz.noe", Line: 1, Col: 1}

	// Build real mod-2^8 Collatz sieve rules.
	sieveRules, err := num.CollatzSieve(8)
	if err != nil {
		t.Fatalf("num.CollatzSieve(8) failed: %v", err)
	}
	evRules := make([]CollatzRuleEvidence, len(sieveRules))
	for i, r := range sieveRules {
		evRules[i] = CollatzRuleEvidence{
			Residue: r.Residue.String(),
			Steps:   r.Steps,
			A:       r.A.String(),
			B:       r.B.String(),
		}
	}
	sieveOk, _ := NewObligation("cs1", sp, StatusBounded, RuleCollatzSieve, "collatz_sieve(8)", CollatzSieveEvidence{
		K:     8,
		Total: 256,
		Rules: evRules,
	})
	if err := VerifyObligation(&sieveOk); err != nil {
		t.Fatalf("valid CollatzSieve(8) failed: %v", err)
	}

	// Negative: promoted to PROVED.
	sievePromo, _ := NewObligation("cs2", sp, StatusProved, RuleCollatzSieve, "collatz_sieve(8)", CollatzSieveEvidence{
		K:     8,
		Total: 256,
		Rules: evRules,
	})
	assertErrCode(t, VerifyObligation(&sievePromo), "E_CERT_PROMOTION_FORBIDDEN")

	// Negative: tampered B coefficient.
	badB := append([]CollatzRuleEvidence(nil), evRules...)
	badB[0].B = "999999"
	sieveBadB, _ := NewObligation("cs3", sp, StatusBounded, RuleCollatzSieve, "bad B", CollatzSieveEvidence{
		K:     8,
		Total: 256,
		Rules: badB,
	})
	assertErrCode(t, VerifyObligation(&sieveBadB), "E_CERT_INVALID")

	// Negative: non-contracting residue (n = 16*t + 3 after 1 step -> 48*t + 10, does not contract).
	nonContract, _ := NewObligation("cs4", sp, StatusBounded, RuleCollatzSieve, "non-contracting", CollatzSieveEvidence{
		K:     4,
		Total: 16,
		Rules: []CollatzRuleEvidence{{Residue: "3", Steps: 1, A: "48", B: "10"}},
	})
	assertErrCode(t, VerifyObligation(&nonContract), "E_CERT_INVALID")

	// Negative: duplicate residue.
	dupRules := []CollatzRuleEvidence{evRules[0], evRules[0]}
	sieveDup, _ := NewObligation("cs5", sp, StatusBounded, RuleCollatzSieve, "dup", CollatzSieveEvidence{
		K:     8,
		Total: 256,
		Rules: dupRules,
	})
	assertErrCode(t, VerifyObligation(&sieveDup), "E_CERT_INVALID")

	// Negative: wrong Total.
	sieveTotal, _ := NewObligation("cs6", sp, StatusBounded, RuleCollatzSieve, "bad total", CollatzSieveEvidence{
		K:     8,
		Total: 255,
		Rules: evRules,
	})
	assertErrCode(t, VerifyObligation(&sieveTotal), "E_CERT_INVALID")

	// Build real CollatzRange [1, 1000] certificate.
	res, err := num.CollatzRange(num.NewInt(1), num.NewInt(1000))
	if err != nil {
		t.Fatalf("num.CollatzRange failed: %v", err)
	}
	rangeEv := CollatzRangeEvidence{
		Lo:       "1",
		Hi:       "1000",
		Limit:    10000,
		MaxSteps: res.MaxSteps,
		MaxStepN: res.MaxStepN.String(),
		MaxPeak:  res.MaxPeak.String(),
		MaxPeakN: res.MaxPeakN.String(),
	}
	rangeOk, _ := NewObligation("cr1", sp, StatusBounded, RuleCollatzRange, "collatz_range(1, 1000)", rangeEv)
	if err := VerifyObligation(&rangeOk); err != nil {
		t.Fatalf("valid CollatzRange failed: %v", err)
	}

	// Negative: promoted to PROVED.
	rangePromo, _ := NewObligation("cr2", sp, StatusProved, RuleCollatzRange, "collatz_range(1, 1000)", rangeEv)
	assertErrCode(t, VerifyObligation(&rangePromo), "E_CERT_PROMOTION_FORBIDDEN")

	// Negative: wrong MaxSteps.
	badSteps := rangeEv
	badSteps.MaxSteps++
	rangeBadSteps, _ := NewObligation("cr3", sp, StatusBounded, RuleCollatzRange, "bad steps", badSteps)
	assertErrCode(t, VerifyObligation(&rangeBadSteps), "E_CERT_INVALID")

	// Negative: wrong MaxPeak.
	badPeak := rangeEv
	badPeak.MaxPeak = "1"
	rangeBadPeak, _ := NewObligation("cr4", sp, StatusBounded, RuleCollatzRange, "bad peak", badPeak)
	assertErrCode(t, VerifyObligation(&rangeBadPeak), "E_CERT_INVALID")

	// Negative: wrong MaxStepN / MaxPeakN.
	badStepN := rangeEv
	badStepN.MaxStepN = "2"
	rangeBadStepN, _ := NewObligation("cr5", sp, StatusBounded, RuleCollatzRange, "bad step n", badStepN)
	assertErrCode(t, VerifyObligation(&rangeBadStepN), "E_CERT_INVALID")

	// Negative: count exceeds Limit.
	tooWide := rangeEv
	tooWide.Limit = 999
	rangeTooWide, _ := NewObligation("cr6", sp, StatusBounded, RuleCollatzRange, "over limit", tooWide)
	assertErrCode(t, VerifyObligation(&rangeTooWide), "E_CERT_INVALID")
}

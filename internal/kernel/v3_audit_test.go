package kernel

import (
	"encoding/json"
	"math/big"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/sat/rup"
)

func auditSpan() diag.Span {
	return diag.Span{File: "v3_audit.noe", Line: 1, Col: 1, EndCol: 1}
}

func auditSmtUnsat(t *testing.T, id, goal, atomExpr string) Obligation {
	t.Helper()
	ob, err := NewObligation(id, auditSpan(), StatusProved, RuleSmtUnsat, goal, SmtUnsatEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
		Atoms:   []SmtAtom{{Var: 0, Kind: "lra", Expr: atomExpr}},
		Trace:   []rup.Clause{{}},
	})
	if err != nil {
		t.Fatal(err)
	}
	return ob
}

func auditRupSub(t *testing.T, id, goal string) Obligation {
	t.Helper()
	ob, err := NewObligation(id, auditSpan(), StatusProved, RuleSatUnsatRup, goal, SatUnsatRupEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{
			{rup.Lit(0, false), rup.Lit(1, false)},
			{rup.Lit(0, true)},
			{rup.Lit(1, true)},
		},
		Trace: []rup.Clause{{}},
	})
	if err != nil {
		t.Fatal(err)
	}
	return ob
}

// 1. Quantum tol bound: enforce 0 < tol <= 0.1 (ComplexIV defaults omitted 0 to 1e-12).
func TestV3Audit_QuantumTolBound(t *testing.T) {
	sp := auditSpan()
	id2 := [][]ComplexRatEntry{
		{{"1", "0"}, {"0", "0"}},
		{{"0", "0"}, {"1", "0"}},
	}
	id2IV := [][]ComplexIVEntry{
		{{Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}},
		{{Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}},
	}

	// Valid ComplexIV (omitted tol defaults to 1e-12, and boundary tol == 0.1 allowed).
	for _, tol := range []float64{0, 1e-9, maxQuantumTol} {
		ob, _ := NewObligation("qiv-ok", sp, StatusCertified, RuleQuantumCert, "I unitary",
			QuantumCertEvidence{Kind: "unitary", Mode: "ComplexIV", AIv: id2IV, Tol: tol, Prec: 64})
		if err := VerifyObligation(&ob); err != nil {
			t.Fatalf("ComplexIV tol=%v should be accepted, got: %v", tol, err)
		}
	}
	// Forgery ComplexIV: tol > 0.1 (0.11, 1e300), negative, and -0.0.
	for _, tol := range []float64{0.11, 1e300, -1e-6} {
		ob, _ := NewObligation("qiv-bad", sp, StatusCertified, RuleQuantumCert, "I unitary",
			QuantumCertEvidence{Kind: "unitary", Mode: "ComplexIV", AIv: id2IV, Tol: tol, Prec: 64})
		assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
	}
	// Raw JSON -0.0 / NaN / Inf in ComplexIV.
	for _, rawTol := range []string{"-0.0", "1e309"} {
		ob := Obligation{
			ID:     "qiv-raw",
			Span:   sp,
			Status: StatusCertified,
			Rule:   RuleQuantumCert,
			Goal:   "I unitary",
			Evidence: json.RawMessage(`{"kind":"unitary","mode":"ComplexIV","a_iv":[[{"re":["1","1"],"im":["0","0"]},{"re":["0","0"],"im":["0","0"]}],[{"re":["0","0"],"im":["0","0"]},{"re":["1","1"],"im":["0","0"]}]],"tol":` + rawTol + `,"prec":64}`),
		}
		assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
	}

	// Valid float64 (1e-9 and boundary 0.1).
	for _, tol := range []float64{1e-9, maxQuantumTol} {
		ob, _ := NewObligation("qf-ok", sp, StatusChecked, RuleQuantumCert, "I unitary",
			QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: id2, Tol: tol})
		if err := VerifyObligation(&ob); err != nil {
			t.Fatalf("float64 tol=%v should be accepted, got: %v", tol, err)
		}
	}
	// Forgery float64: 0, <0, >0.1, 1e300.
	for _, tol := range []float64{0, -1e-9, 0.11, 1e300} {
		ob, _ := NewObligation("qf-bad", sp, StatusChecked, RuleQuantumCert, "I unitary",
			QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: id2, Tol: tol})
		assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
	}
}

// 2. Ideal goal binding: reject empty o.Goal and literal <gens> / ⟨gens⟩ placeholder.
func TestV3Audit_IdealGoalBinding(t *testing.T) {
	sp := auditSpan()
	ev := GrobnerIdealEvidence{
		Target:    "x^2 - y^2",
		Gens:      []string{"x - y"},
		Cofactors: []string{"x + y"},
		Vars:      []string{"x", "y"},
	}

	// Positive: exact Unicode and ASCII generator bindings.
	for _, goal := range []string{"x^2 - y^2 ∈ ⟨x - y⟩", "x^2 - y^2 in <x - y>"} {
		ob, _ := NewObligation("gb-ok", sp, StatusProved, RuleGrobnerIdeal, goal, ev)
		if err := VerifyObligation(&ob); err != nil {
			t.Fatalf("valid ideal goal %q failed: %v", goal, err)
		}
	}

	// Forgeries: empty goal, literal placeholder gens/GENS, empty <>, wrong gen, wrong target.
	badGoals := []string{
		"",
		"   ",
		"x^2 - y^2 in <gens>",
		"x^2 - y^2 ∈ ⟨gens⟩",
		"x^2 - y^2 in <GENS>",
		"x^2 - y^2 in <>",
		"x^2 - y^2 ∈ ⟨⟩",
		"x^2 - y^2 in <x + y>",
		"x^2 + y^2 in <x - y>",
		"x^2 - y^2 in <x - y, y>",
	}
	for _, goal := range badGoals {
		ob, _ := NewObligation("gb-bad", sp, StatusProved, RuleGrobnerIdeal, goal, ev)
		assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
	}

	// Nullstellensatz positive & placeholder rejection.
	nsEv := NullstellensatzEvidence{
		Gens:      []string{"x*y - 1", "x"},
		Cofactors: []string{"-1", "y"},
		Vars:      []string{"x", "y"},
	}
	nsOK, _ := NewObligation("ns-ok", sp, StatusProved, RuleNullstellensatz, "1 ∈ ⟨x*y - 1, x⟩", nsEv)
	if err := VerifyObligation(&nsOK); err != nil {
		t.Fatalf("valid Nullstellensatz failed: %v", err)
	}
	for _, goal := range []string{"", "1 ∈ ⟨gens⟩", "1 in <gens>", "1 in <x*y - 1, y>"} {
		nsBad, _ := NewObligation("ns-bad", sp, StatusProved, RuleNullstellensatz, goal, nsEv)
		assertErrCode(t, VerifyObligation(&nsBad), "E_CERT_INVALID")
	}
}

// 3. Sub-proof semantic binding: close checkSmtSubProofBindsVars bypass for non-SmtUnsat rules.
func TestV3Audit_SubProofSemanticBinding(t *testing.T) {
	sp := auditSpan()

	polyTrivial, _ := NewObligation("pe-triv", sp, StatusProved, RulePolyEq, "base",
		PolyEqEvidence{LHS: "x", RHS: "x"})
	polyNonTriv, _ := NewObligation("pe-nt", sp, StatusProved, RulePolyEq, "base: x == 0",
		PolyEqEvidence{LHS: "x + x", RHS: "2 * x"})
	linArithSub, _ := NewObligation("la-sub", sp, StatusProved, RuleLinArith, "step: x >= 0",
		LinArithEvidence{
			A:       [][]string{{"1"}, {"-1"}},
			B:       []string{"0", "-1"},
			Strict:  []bool{false, false},
			FarkasY: []string{"1", "1"},
		})
	reflSub, _ := NewObligation("rf-sub", sp, StatusProved, RuleRefl, "safe: x == 0",
		ReflEvidence{Expr: "x"})
	smtUnrel := auditSmtUnsat(t, "su-unrel", "base: x == 0", "y >= 0")
	smtKWOnly := auditSmtUnsat(t, "su-kw", "base", "x == 0")
	smtBoundBase := auditSmtUnsat(t, "su-base", "base: x == 0", "x == 0")
	smtBoundStep := auditSmtUnsat(t, "su-step", "step: x_next == x + 1", "x >= 0")
	smtBoundSafe := auditSmtUnsat(t, "su-safe", "safe: x >= 0", "x >= 0")
	rupBase := auditRupSub(t, "rup-b", "NOT(base_unsafe)")
	rupStep := auditRupSub(t, "rup-s", "NOT(ind_step_unsafe)")
	rupSafe := auditRupSub(t, "rup-p", "NOT(safety_violated_inductive)")

	// BmcCert k_induction accepts bound SmtUnsat and eval-emitted SatUnsatRup.
	bmcEv := BmcCertEvidence{Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x >= 0"}
	bmcOK, _ := NewObligation("bmc-ok", sp, StatusProved, RuleBmcCert, "k-ind", bmcEv, smtBoundBase, smtBoundStep, smtBoundSafe)
	if err := VerifyObligation(&bmcOK); err != nil {
		t.Fatalf("valid BmcCert k_induction (SmtUnsat) failed: %v", err)
	}
	bmcRupOK, _ := NewObligation("bmc-rup-ok", sp, StatusProved, RuleBmcCert, "k-ind", bmcEv, rupBase, rupStep, rupSafe)
	if err := VerifyObligation(&bmcRupOK); err != nil {
		t.Fatalf("valid BmcCert k_induction (SatUnsatRup) failed: %v", err)
	}
	// BmcCert k_induction rejects PolyEq("x==x"), non-trivial PolyEq, LinArith, Refl, unrelated/kw-only SmtUnsat.
	for name, badSub := range map[string]Obligation{
		"poly_trivial":    polyTrivial,
		"poly_nontrivial": polyNonTriv,
		"lin_arith":       linArithSub,
		"refl":            reflSub,
		"smt_unrelated":   smtUnrel,
		"smt_kw_only":     smtKWOnly,
	} {
		ob, _ := NewObligation("bmc-bad-"+name, sp, StatusProved, RuleBmcCert, "k-ind", bmcEv, badSub, smtBoundStep, smtBoundSafe)
		if err := VerifyObligation(&ob); err == nil {
			t.Errorf("BmcCert k_induction accepted forged sub-proof %s", name)
		}
	}

	// SynthCert smt rejects keyword-only goal and unrelated atoms.
	synEv := SynthCertEvidence{Spec: "res == 2*x", Candidate: "x + x", Mode: "smt"}
	synOK, _ := NewObligation("syn-ok", sp, StatusProved, RuleSynthCert, "double", synEv,
		auditSmtUnsat(t, "syn-sp", "UNSAT ¬spec (x + x != 2*x)", "x + x == 2*x"))
	if err := VerifyObligation(&synOK); err != nil {
		t.Fatalf("valid SynthCert smt failed: %v", err)
	}
	synKW, _ := NewObligation("syn-kw", sp, StatusProved, RuleSynthCert, "double", synEv,
		auditSmtUnsat(t, "syn-sp-kw", "spec", "x + x == 2*x"))
	assertErrCode(t, VerifyObligation(&synKW), "E_CERT_INVALID")

	// LoopInvariant rejects PolyEq("x==x"), LinArith, Refl, unrelated SmtUnsat, unrelated BoundedForall.
	loopEv := LoopInvariantEvidence{
		Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x >= 0", Post: "x == 10", Variant: "10 - x",
	}
	bfUnrel, _ := NewObligation("bf-unrel", sp, StatusBounded, RuleBoundedForall, "term: variant 10 - x",
		BoundedForallEvidence{Var: "z", Lo: "0", Hi: "5", Expr: "z >= 0", Limit: 10})
	bfBound, _ := NewObligation("bf-ok", sp, StatusBounded, RuleBoundedForall, "term: variant 10 - x",
		BoundedForallEvidence{Var: "x", Lo: "0", Hi: "5", Expr: "10 - x >= 0", Limit: 10})
	liOK, _ := NewObligation("li-ok", sp, StatusBounded, RuleLoopInvariant, "loop", loopEv,
		smtBoundBase, smtBoundStep, auditSmtUnsat(t, "su-post", "post: x == 10", "x == 10"), bfBound)
	if err := VerifyObligation(&liOK); err != nil {
		t.Fatalf("valid LoopInvariant failed: %v", err)
	}
	liPolyTriv, _ := NewObligation("li-pt", sp, StatusProved, RuleLoopInvariant, "loop", loopEv,
		polyTrivial, smtBoundStep, auditSmtUnsat(t, "su-post", "post: x == 10", "x == 10"))
	assertErrCode(t, VerifyObligation(&liPolyTriv), "E_CERT_INVALID")
	liLin, _ := NewObligation("li-la", sp, StatusProved, RuleLoopInvariant, "loop", loopEv,
		smtBoundBase, linArithSub, auditSmtUnsat(t, "su-post", "post: x == 10", "x == 10"))
	assertErrCode(t, VerifyObligation(&liLin), "E_CERT_INVALID")
	liRefl, _ := NewObligation("li-rf", sp, StatusProved, RuleLoopInvariant, "loop", loopEv,
		smtBoundBase, smtBoundStep, reflSub)
	assertErrCode(t, VerifyObligation(&liRefl), "E_CERT_INVALID")
	liUnrel, _ := NewObligation("li-un", sp, StatusProved, RuleLoopInvariant, "loop", loopEv,
		smtUnrel, smtBoundStep, auditSmtUnsat(t, "su-post", "post: x == 10", "x == 10"))
	assertErrCode(t, VerifyObligation(&liUnrel), "E_CERT_INVALID")
	liBFUnrel, _ := NewObligation("li-bf", sp, StatusBounded, RuleLoopInvariant, "loop", loopEv,
		smtBoundBase, smtBoundStep, auditSmtUnsat(t, "su-post", "post: x == 10", "x == 10"), bfUnrel)
	assertErrCode(t, VerifyObligation(&liBFUnrel), "E_CERT_INVALID")
}

// 4. IntervalBound REFUTED witness must lie inside ev.Boxes and any 1D goal domain.
func TestV3Audit_IntervalRefutedDomainCheck(t *testing.T) {
	sp := auditSpan()

	inBox, _ := NewObligation("iv-in", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0", IntervalBoundEvidence{
		Expr:    "x^2 - 1",
		Vars:    []string{"x"},
		Op:      ">=",
		Boxes:   []IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
		Witness: map[string]string{"x": "1/2"},
	})
	if err := VerifyObligation(&inBox); err != nil {
		t.Fatalf("valid in-box REFUTED failed: %v", err)
	}

	outBox, _ := NewObligation("iv-out", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0", IntervalBoundEvidence{
		Expr:    "x^2 - 1",
		Vars:    []string{"x"},
		Op:      ">=",
		Boxes:   []IntervalBox{{Bounds: map[string][2]string{"x": {"2", "3"}}}},
		Witness: map[string]string{"x": "1/2"},
	})
	assertErrCode(t, VerifyObligation(&outBox), "E_CERT_INVALID")

	inGoal, _ := NewObligation("iv-goal-in", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0 on [0, 2]", IntervalBoundEvidence{
		Expr:    "x^2 - 1",
		Vars:    []string{"x"},
		Op:      ">=",
		Witness: map[string]string{"x": "1/2"},
	})
	if err := VerifyObligation(&inGoal); err != nil {
		t.Fatalf("valid in-goal REFUTED failed: %v", err)
	}

	outGoal, _ := NewObligation("iv-goal-out", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0 on [2, 4]", IntervalBoundEvidence{
		Expr:    "x^2 - 1",
		Vars:    []string{"x"},
		Op:      ">=",
		Witness: map[string]string{"x": "1/2"},
	})
	assertErrCode(t, VerifyObligation(&outGoal), "E_CERT_INVALID")

	missingVar, _ := NewObligation("iv-miss", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0 on [0, 2]", IntervalBoundEvidence{
		Expr:    "1 - 2",
		Vars:    []string{"x"},
		Op:      ">=",
		Witness: map[string]string{},
	})
	assertErrCode(t, VerifyObligation(&missingVar), "E_CERT_INVALID")
}

// 5. ODE step-count cap: reject len(ev.Steps) > 100,000.
func TestV3Audit_OdeStepCap(t *testing.T) {
	steps := make([]OdeStepEvidence, maxOdeSteps+1)
	ob, err := NewObligation("ode-cap", auditSpan(), StatusCertified, RuleOdeEnclosure, "ode", OdeEnclosureEvidence{
		TVar:  "t",
		Vars:  []string{"y"},
		RHS:   []string{"y"},
		Steps: steps,
		Prec:  64,
	})
	if err != nil {
		t.Fatal(err)
	}
	assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
}

// 6. SmtModel: reject duplicate a.Var and reject 'bv' atoms routed through rational eval.
func TestV3Audit_SmtModelDupVarAndBV(t *testing.T) {
	sp := auditSpan()

	ok, _ := NewObligation("sm-ok", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}},
		Model:   []bool{true},
		RatEnv:  map[string]string{"x": "5"},
		Atoms:   []SmtAtom{{Var: 0, Kind: "lra", Expr: "x == 5"}},
	})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid SmtModel failed: %v", err)
	}

	dup, _ := NewObligation("sm-dup", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}},
		Model:   []bool{true},
		RatEnv:  map[string]string{"x": "5"},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lra", Expr: "x == 5"},
			{Var: 0, Kind: "lra", Expr: "x >= 0"},
		},
	})
	assertErrCode(t, VerifyObligation(&dup), "E_CERT_INVALID")

	for _, expr := range []string{"x == 5", ""} {
		bvOb, _ := NewObligation("sm-bv", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}},
			Model:   []bool{true},
			RatEnv:  map[string]string{"x": "5"},
			Atoms:   []SmtAtom{{Var: 0, Kind: "bv", Expr: expr}},
		})
		assertErrCode(t, VerifyObligation(&bvOb), "E_CERT_INVALID")
	}
}

// 7. verifyGapFreeCover rejects empty, d == 0, and mismatched-dimension covers.
func TestV3Audit_VerifyGapFreeCoverDegenerate(t *testing.T) {
	if err := verifyGapFreeCover(nil); err == nil {
		t.Fatal("expected error for empty cover")
	}
	if err := verifyGapFreeCover([]ratBox{{lo: nil, hi: nil}}); err == nil {
		t.Fatal("expected error for zero-dimensional cover")
	}
	if err := verifyGapFreeCover([]ratBox{
		{lo: []*big.Rat{big.NewRat(0, 1)}, hi: []*big.Rat{big.NewRat(1, 1)}},
		{lo: []*big.Rat{big.NewRat(0, 1), big.NewRat(0, 1)}, hi: []*big.Rat{big.NewRat(1, 1), big.NewRat(1, 1)}},
	}); err == nil {
		t.Fatal("expected error for dimension mismatch cover")
	}
	if err := verifyGapFreeCover([]ratBox{
		{lo: []*big.Rat{big.NewRat(-1, 1)}, hi: []*big.Rat{big.NewRat(0, 1)}},
		{lo: []*big.Rat{big.NewRat(0, 1)}, hi: []*big.Rat{big.NewRat(1, 1)}},
	}); err != nil {
		t.Fatalf("valid 1D cover failed: %v", err)
	}

	// End-to-end via IntervalBound with empty Vars (d == 0).
	ob, _ := NewObligation("iv-d0", auditSpan(), StatusCertified, RuleIntervalBound, "1 >= 0", IntervalBoundEvidence{
		Expr:  "1",
		Vars:  []string{},
		Op:    ">=",
		Boxes: []IntervalBox{{Bounds: map[string][2]string{}}},
	})
	assertErrCode(t, VerifyObligation(&ob), "E_CERT_INVALID")
}

// 8. Unique Obligation.ID and 64 lowercase hex SourceSHA256 format check.
func TestV3Audit_UniqueIDAndSourceSHA256(t *testing.T) {
	sp := auditSpan()
	o1, _ := NewObligation("id-1", sp, StatusProved, RuleRefl, "x == x", ReflEvidence{Expr: "x"})
	o2, _ := NewObligation("id-2", sp, StatusProved, RuleRefl, "y == y", ReflEvidence{Expr: "y"})
	o1Dup, _ := NewObligation("id-1", sp, StatusProved, RuleRefl, "z == z", ReflEvidence{Expr: "z"})

	// Valid empty and 64 lowercase hex SourceSHA256.
	if err := Verify(FinalizeCert("", []Obligation{o1, o2})); err != nil {
		t.Fatalf("empty source_sha256 should be accepted: %v", err)
	}
	validSHA := strings.Repeat("0123456789abcdef", 4)
	if err := Verify(FinalizeCert(validSHA, []Obligation{o1, o2})); err != nil {
		t.Fatalf("valid 64-hex source_sha256 should be accepted: %v", err)
	}

	// Invalid SourceSHA256 formats (even with valid recomputed digest!).
	for _, badSHA := range []string{
		"deadbeef",
		strings.Repeat("A", 64),
		strings.Repeat("a", 63),
		strings.Repeat("a", 65),
		strings.Repeat("g", 64),
	} {
		assertErrCode(t, Verify(FinalizeCert(badSHA, []Obligation{o1})), "E_CERT_INVALID")
	}

	// Duplicate top-level Obligation.ID (even with valid recomputed digest!).
	assertErrCode(t, Verify(FinalizeCert(validSHA, []Obligation{o1, o1Dup})), "E_CERT_INVALID")
}

// 9. Wave 3 red-team remediations (#353): BMC/Loop forgeries, IntervalBound 1D bypass,
// nested EUF congruence, PolyEq/LinArith goal binding, Induction1D bound, tol caps.
func TestV3RedTeamRemediations(t *testing.T) {
	sp := auditSpan()

	dummyRup1 := func(id, goal string) Obligation {
		ob, err := NewObligation(id, sp, StatusProved, RuleSatUnsatRup, goal, SatUnsatRupEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
			Trace:   []rup.Clause{{}},
		})
		if err != nil {
			t.Fatal(err)
		}
		return ob
	}

	// 1a. BmcCert k_induction dummy 1-var RUP forgery & bare keyword goals.
	falseBmc := BmcCertEvidence{
		Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 0",
	}
	bmcRupForge, _ := NewObligation("bmc-rf", sp, StatusProved, RuleBmcCert, "FALSE",
		falseBmc, dummyRup1("r1", "base"), dummyRup1("r2", "step"), dummyRup1("r3", "safe"))
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{bmcRupForge})), "E_CERT_INVALID")

	// 1b. BmcCert k_induction dummy SmtUnsat with unrelated atom x == 0 and goal "step: x".
	bmcSmtForge, _ := NewObligation("bmc-sf", sp, StatusProved, RuleBmcCert, "FALSE",
		falseBmc,
		auditSmtUnsat(t, "s1", "base: x", "x == 0"),
		auditSmtUnsat(t, "s2", "step: x", "x == 0"),
		auditSmtUnsat(t, "s3", "safe: x", "x == 0"))
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{bmcSmtForge})), "E_CERT_INVALID")

	// 1c. LoopInvariant dummy 1-var RUP forgery & PolyEq(x + 0 == x) forgery.
	falseLoop := LoopInvariantEvidence{
		Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x < 0", Post: "x == 999",
	}
	liRupForge, _ := NewObligation("li-rf", sp, StatusProved, RuleLoopInvariant, "FALSE",
		falseLoop, dummyRup1("lr1", "base"), dummyRup1("lr2", "step"), dummyRup1("lr3", "post"))
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{liRupForge})), "E_CERT_INVALID")

	polyPlus0 := func(id, goal string) Obligation {
		ob, _ := NewObligation(id, sp, StatusProved, RulePolyEq, goal, PolyEqEvidence{LHS: "x + 0", RHS: "x"})
		return ob
	}
	liPolyForge, _ := NewObligation("li-pf", sp, StatusProved, RuleLoopInvariant, "FALSE",
		falseLoop, polyPlus0("lp1", "base: x"), polyPlus0("lp2", "step: x"), polyPlus0("lp3", "post: x"))
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{liPolyForge})), "E_CERT_INVALID")

	// 2. IntervalBound REFUTED 1D goal domain bypass via dummy extra var (both orders).
	for _, vars := range [][]string{{"x", "y"}, {"y", "x"}} {
		ivBypass, _ := NewObligation("iv-mv", sp, StatusRefuted, RuleIntervalBound, "x^2 - 1 >= 0 on [2, 4]",
			IntervalBoundEvidence{
				Expr: "x^2 - 1", Vars: vars, Op: ">=",
				Witness: map[string]string{"x": "1/2", "y": "0"},
			})
		assertErrCode(t, Verify(FinalizeCert("", []Obligation{ivBypass})), "E_CERT_INVALID")
	}

	// 3. SmtModel nested EUF congruence violation (x == y implies g(f(x)) == g(f(y))).
	smtNestBad, _ := NewObligation("sm-nest", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
		NumVars:    1,
		Clauses:    []rup.Clause{{rup.Lit(0, false)}},
		Model:      []bool{true},
		EufClasses: [][]string{{"x", "y"}, {"g(f(x))"}, {"g(f(y))"}},
		Atoms:      []SmtAtom{{Var: 0, Kind: "neq", Expr: "g(f(x)) != g(f(y))"}},
	})
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{smtNestBad})), "E_CERT_INVALID")

	// Valid deep nested EUF congruence succeeds.
	smtNestOK, _ := NewObligation("sm-nest-ok", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
		NumVars:    1,
		Clauses:    []rup.Clause{{rup.Lit(0, false)}},
		Model:      []bool{true},
		EufClasses: [][]string{{"x", "y"}, {"g(f(x))", "g(f(y))"}},
		Atoms:      []SmtAtom{{Var: 0, Kind: "eq", Expr: "g(f(x)) == g(f(y))"}},
	})
	if err := Verify(FinalizeCertV2("", []Obligation{smtNestOK})); err != nil {
		t.Fatalf("valid nested EUF SmtModel failed: %v", err)
	}

	// Unlisted nested EUF congruence violation caught via atom alone.
	smtUnlistedBad, _ := NewObligation("sm-unlisted", sp, StatusProved, RuleSmtModel, "SAT", SmtModelEvidence{
		NumVars:    1,
		Clauses:    []rup.Clause{{rup.Lit(0, false)}},
		Model:      []bool{true},
		EufClasses: [][]string{{"x", "y"}},
		Atoms:      []SmtAtom{{Var: 0, Kind: "neq", Expr: "g(f(x)) != g(f(y))"}},
	})
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{smtUnlistedBad})), "E_CERT_INVALID")

	// 4. PolyEq non-equality goal and LinArith false/prose PROVED goals rejected.
	peBadGoal, _ := NewObligation("pe-bg", sp, StatusProved, RulePolyEq, "Riemann Hypothesis",
		PolyEqEvidence{LHS: "x", RHS: "x"})
	assertErrCode(t, Verify(FinalizeCert("", []Obligation{peBadGoal})), "E_CERT_INVALID")

	for _, badGoal := range []string{"1 == 2 (Riemann Hypothesis)", "1 == 2", "Riemann Hypothesis", "3 < 2"} {
		laBad, _ := NewObligation("la-bg", sp, StatusProved, RuleLinArith, badGoal, LinArithEvidence{
			A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "-1"}, Strict: []bool{false, false}, FarkasY: []string{"1", "1"},
		})
		assertErrCode(t, Verify(FinalizeCert("", []Obligation{laBad})), "E_CERT_INVALID")
	}

	// 5. Induction1D rejects non-integer >= bound.
	indOb, _ := NewObligation("ind-bad", sp, StatusProved, RuleInduction1D, "forall n >= foo: n == n",
		Induction1DEvidence{BaseGoal: "0 == 0", StepGoal: "k == k => k+1 == k+1"},
		dummyRup1("ib", "0 == 0"), dummyRup1("is", "k == k => k+1 == k+1"))
	assertErrCode(t, Verify(FinalizeCert("", []Obligation{indOb})), "E_CERT_INVALID")

	// 6. CheckedSim & PdeMonitor reject tol > 1.0.
	csTol, _ := NewObligation("cs-tol", sp, StatusChecked, RuleCheckedSim, "energy",
		CheckedSimEvidence{Method: "rk4", Steps: 1, MaxDH: 1e299, Tol: 1e300})
	assertErrCode(t, Verify(FinalizeCert("", []Obligation{csTol})), "E_CERT_INVALID")

	pdeTol, _ := NewObligation("pde-tol", sp, StatusChecked, RulePdeMonitor, "pde",
		PdeMonitorEvidence{Scheme: "fd", CFL: 0.5, CFLLimit: 1.0, MaxDiv: 1e299, NormErr: 1e299, EnergyRatio: 1e299, Tol: 1e300})
	assertErrCode(t, Verify(FinalizeCertV2("", []Obligation{pdeTol})), "E_CERT_INVALID")
}


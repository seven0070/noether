package bmc

import (
	"math"
	"math/big"
	"testing"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

func TestMutexBuggy(t *testing.T) {
	sys := MutexBuggy()

	// At k=0 both processes start outside CS, so safety holds at depth 0 (BOUNDED only).
	r0, err := Check(sys, 0)
	if err != nil {
		t.Fatalf("Check(MutexBuggy, 0) error: %v", err)
	}
	if r0.Status != "BOUNDED" {
		t.Fatalf("Check(MutexBuggy, 0) status = %q, want BOUNDED", r0.Status)
	}
	if r0.BaseProof == nil || !r0.BaseProof.Verified {
		t.Fatalf("expected verified base UNSAT proof at k=0")
	}
	if err := rup.VerifyUNSAT(r0.BaseProof.CNF.NumVars, r0.BaseProof.CNF.Clauses, r0.BaseProof.RUPTrace); err != nil {
		t.Fatalf("independent rup.VerifyUNSAT failed: %v", err)
	}

	// At k>=1 the check-then-act race lets both processes enter CS simultaneously.
	for _, k := range []int{1, 3} {
		res, err := Check(sys, k)
		if err != nil {
			t.Fatalf("Check(MutexBuggy, %d) error: %v", k, err)
		}
		if res.Status != "REFUTED" {
			t.Fatalf("Check(MutexBuggy, %d) status = %q, want REFUTED", k, res.Status)
		}
		if res.FailingStep < 1 || res.FailingStep >= len(res.Trace) {
			t.Fatalf("unexpected failing step %d for trace len %d", res.FailingStep, len(res.Trace))
		}
		bad := res.Trace[res.FailingStep]
		if !bad["cs0"] || !bad["cs1"] {
			t.Fatalf("expected both processes in critical section at step %d, got %v", res.FailingStep, bad)
		}
		if len(res.Trace[0]) != 2 || res.Trace[0]["cs0"] || res.Trace[0]["cs1"] {
			t.Fatalf("unexpected initial state %v", res.Trace[0])
		}
		t.Logf("MutexBuggy refuted at k=%d:\n%s", k, FormatTrace(sys.StateVars, res.Trace))
	}

	// k-induction must also refute MutexBuggy cleanly.
	ind, err := CheckKInduction(sys, 2)
	if err != nil {
		t.Fatalf("CheckKInduction(MutexBuggy, 2) error: %v", err)
	}
	if ind.Status != "REFUTED" || ind.Mode != "k_induction" {
		t.Fatalf("CheckKInduction(MutexBuggy, 2) = (%s, %s), want (REFUTED, k_induction)", ind.Status, ind.Mode)
	}
}

func TestMutexFixed(t *testing.T) {
	sys := MutexFixed()

	// Plain BMC must never claim PROVED — only BOUNDED.
	bmcRes, err := Check(sys, 5)
	if err != nil {
		t.Fatalf("Check(MutexFixed, 5) error: %v", err)
	}
	if bmcRes.Status != "BOUNDED" {
		t.Fatalf("Check(MutexFixed, 5) status = %q, want BOUNDED", bmcRes.Status)
	}
	if bmcRes.BaseProof == nil || !bmcRes.BaseProof.Verified {
		t.Fatalf("expected verified RUP proof for Check(MutexFixed, 5)")
	}
	if err := rup.VerifyUNSAT(bmcRes.BaseProof.CNF.NumVars, bmcRes.BaseProof.CNF.Clauses, bmcRes.BaseProof.RUPTrace); err != nil {
		t.Fatalf("independent rup.VerifyUNSAT on BMC base failed: %v", err)
	}

	// 1-induction must upgrade honestly to PROVED with both base and step RUP-verified.
	indRes, err := CheckKInduction(sys, 1)
	if err != nil {
		t.Fatalf("CheckKInduction(MutexFixed, 1) error: %v", err)
	}
	if indRes.Status != "PROVED" {
		t.Fatalf("CheckKInduction(MutexFixed, 1) status = %q, want PROVED (%s)", indRes.Status, indRes.Reason)
	}
	if indRes.BaseProof == nil || !indRes.BaseProof.Verified {
		t.Fatalf("missing verified base proof")
	}
	if indRes.StepProof == nil || !indRes.StepProof.Verified {
		t.Fatalf("missing verified step proof")
	}
	if err := rup.VerifyUNSAT(indRes.BaseProof.CNF.NumVars, indRes.BaseProof.CNF.Clauses, indRes.BaseProof.RUPTrace); err != nil {
		t.Fatalf("independent base rup.VerifyUNSAT failed: %v", err)
	}
	if err := rup.VerifyUNSAT(indRes.StepProof.CNF.NumVars, indRes.StepProof.CNF.Clauses, indRes.StepProof.RUPTrace); err != nil {
		t.Fatalf("independent step rup.VerifyUNSAT failed: %v", err)
	}

	// Non-vacuity check: verify both cs0=true and cs1=true are genuinely reachable.
	reachCS0 := sys
	reachCS0.Safe = func(s map[string]sat.BoolExpr) sat.BoolExpr { return sat.BNot{X: s["cs0"]} }
	r0, err := Check(reachCS0, 2)
	if err != nil || r0.Status != "REFUTED" {
		t.Fatalf("MutexFixed cs0 should be reachable: status=%v err=%v", r0, err)
	}
	reachCS1 := sys
	reachCS1.Safe = func(s map[string]sat.BoolExpr) sat.BoolExpr { return sat.BNot{X: s["cs1"]} }
	r1, err := Check(reachCS1, 2)
	if err != nil || r1.Status != "REFUTED" {
		t.Fatalf("MutexFixed cs1 should be reachable: status=%v err=%v", r1, err)
	}
}

// counter3Bit builds a 3-bit synchronous mod-8 counter starting at 0,
// with safety predicate (count != badVal).
func counter3Bit(badVal int) System {
	return System{
		Name:      "counter3bit",
		StateVars: []string{"b0", "b1", "b2"},
		Init: And(
			sat.BNot{X: sat.BVar{Name: "b0"}},
			sat.BNot{X: sat.BVar{Name: "b1"}},
			sat.BNot{X: sat.BVar{Name: "b2"}},
		),
		Trans: func(curr, next map[string]sat.BoolExpr) sat.BoolExpr {
			b0, b1, b2 := curr["b0"], curr["b1"], curr["b2"]
			return And(
				sat.BIff{L: next["b0"], R: sat.BNot{X: b0}},
				sat.BIff{L: next["b1"], R: sat.BXor{L: b1, R: b0}},
				sat.BIff{L: next["b2"], R: sat.BXor{L: b2, R: sat.BAnd{L: b1, R: b0}}},
			)
		},
		Safe: func(s map[string]sat.BoolExpr) sat.BoolExpr {
			matchBit := func(v string, bit int) sat.BoolExpr {
				if (badVal>>bit)&1 == 1 {
					return s[v]
				}
				return sat.BNot{X: s[v]}
			}
			isBad := And(matchBit("b0", 0), matchBit("b1", 1), matchBit("b2", 2))
			return sat.BNot{X: isBad}
		},
	}
}

func stateToInt(st map[string]bool) int {
	v := 0
	if st["b0"] {
		v |= 1
	}
	if st["b1"] {
		v |= 2
	}
	if st["b2"] {
		v |= 4
	}
	return v
}

func TestCounterExactFailureDepth(t *testing.T) {
	sys := counter3Bit(4)

	for k := 0; k <= 3; k++ {
		res, err := Check(sys, k)
		if err != nil {
			t.Fatalf("Check(counter, %d) error: %v", k, err)
		}
		if res.Status != "BOUNDED" {
			t.Fatalf("Check(counter, %d) status = %q, want BOUNDED", k, res.Status)
		}
		if res.BaseProof == nil || !res.BaseProof.Verified {
			t.Fatalf("Check(counter, %d) missing verified RUP proof", k)
		}
	}

	// Plain k-induction at k=3 cannot prove safety because 0->1->2->3->4 violates it!
	ind, err := CheckKInduction(sys, 3)
	if err != nil {
		t.Fatalf("CheckKInduction(counter, 3) error: %v", err)
	}
	if ind.Status != "BOUNDED" {
		t.Fatalf("CheckKInduction(counter, 3) status = %q, want BOUNDED", ind.Status)
	}

	// At exact depth k=4, the trace must hit 0 -> 1 -> 2 -> 3 -> 4.
	r4, err := Check(sys, 4)
	if err != nil {
		t.Fatalf("Check(counter, 4) error: %v", err)
	}
	if r4.Status != "REFUTED" {
		t.Fatalf("Check(counter, 4) status = %q, want REFUTED", r4.Status)
	}
	if r4.FailingStep != 4 {
		t.Fatalf("FailingStep = %d, want 4", r4.FailingStep)
	}
	for step := 0; step <= 4; step++ {
		if got := stateToInt(r4.Trace[step]); got != step {
			t.Fatalf("trace[%d] = %d, want %d", step, got, step)
		}
	}
}

func TestCEGISLinearSynthesis(t *testing.T) {
	// Target: f(x) = 2*x + 1 on finite domain x in [-3, 3].
	makeSpec := func(exact bool) SynthSpec {
		return SynthSpec{
			Name: "linear_2x_plus_1",
			Linear: &LinearSpec{
				InputVars:     []string{"x"},
				ParamMin:      -3,
				ParamMax:      3,
				InputMin:      -3,
				InputMax:      3,
				DomainIsExact: exact,
				Check: func(params []int64, inputs []int64) bool {
					val, err := LinearEval(params, inputs)
					if err != nil {
						return false
					}
					want := big.NewInt(2*inputs[0] + 1)
					return val.Cmp(want) == 0
				},
			},
		}
	}

	// Exact finite domain earns PROVED.
	proved, err := Synthesize(makeSpec(true))
	if err != nil {
		t.Fatalf("Synthesize(exact) error: %v", err)
	}
	if proved.Status != "PROVED" {
		t.Fatalf("status = %q, want PROVED (%s)", proved.Status, proved.Reason)
	}
	if proved.Candidate != "2*x + 1" {
		t.Fatalf("candidate = %q, want %q", proved.Candidate, "2*x + 1")
	}
	if proved.Iterations < 2 || len(proved.Counterexamples) == 0 {
		t.Fatalf("expected CEGIS loop to collect counterexamples, got iters=%d cexs=%d", proved.Iterations, len(proved.Counterexamples))
	}

	// Non-exact box stays honestly BOUNDED.
	bounded, err := Synthesize(makeSpec(false))
	if err != nil {
		t.Fatalf("Synthesize(bounded) error: %v", err)
	}
	if bounded.Status != "BOUNDED" {
		t.Fatalf("status = %q, want BOUNDED", bounded.Status)
	}
	if bounded.Candidate != "2*x + 1" {
		t.Fatalf("candidate = %q, want %q", bounded.Candidate, "2*x + 1")
	}

	// Two-variable linear invariant with symbolic verification hook upgrading to PROVED.
	// Find a, b, c such that a*x + b*y + c >= 0 whenever y >= x + 2 (want e.g. -x + y - 2 >= 0).
	invRes, err := Synthesize(SynthSpec{
		Name: "linear_invariant",
		Linear: &LinearSpec{
			InputVars: []string{"x", "y"},
			ParamMin:  -2,
			ParamMax:  2,
			InputMin:  -3,
			InputMax:  3,
			Check: func(params []int64, inputs []int64) bool {
				x, y := inputs[0], inputs[1]
				val, err := LinearEval(params, inputs)
				if err != nil {
					return false
				}
				// Must be non-negative whenever y >= x + 2, AND strictly negative at (0, 0).
				if y >= x+2 {
					return val.Sign() >= 0
				}
				if x == 0 && y == 0 {
					return val.Sign() < 0
				}
				return true
			},
			SymbolicVerify: func(params []int64) (string, []int64, error) {
				// Exact algebraic check: a*x + b*y + c >= 0 for all y >= x+2 iff
				// b >= 0, a+b == 0, and 2*b + c >= 0; plus at (0,0), c < 0.
				a, b, c := params[0], params[1], params[2]
				if c >= 0 {
					return "REFUTED", []int64{0, 0}, nil
				}
				if b < 0 {
					return "REFUTED", []int64{0, 100}, nil
				}
				if a+b != 0 {
					if a+b > 0 {
						return "REFUTED", []int64{-100, -98}, nil
					}
					return "REFUTED", []int64{100, 102}, nil
				}
				if 2*b+c < 0 {
					return "REFUTED", []int64{0, 2}, nil
				}
				return "PROVED", nil, nil
			},
		},
	})
	if err != nil {
		t.Fatalf("Synthesize(linear_invariant) error: %v", err)
	}
	if invRes.Status != "PROVED" {
		t.Fatalf("invariant status = %q, want PROVED (%s)", invRes.Status, invRes.Reason)
	}
	t.Logf("Linear invariant synthesized in %d iters: %s >= 0", invRes.Iterations, invRes.Candidate)

	// Unsatisfiable spec (x^2 cannot be matched by a*x + b on [-2, 2]) must return REFUTED.
	unsatRes, err := Synthesize(SynthSpec{
		Name: "linear_unsat",
		Linear: &LinearSpec{
			InputVars:     []string{"x"},
			ParamMin:      -3,
			ParamMax:      3,
			InputMin:      -2,
			InputMax:      2,
			DomainIsExact: true,
			Check: func(params []int64, inputs []int64) bool {
				val, err := LinearEval(params, inputs)
				if err != nil {
					return false
				}
				return val.Cmp(big.NewInt(inputs[0]*inputs[0])) == 0
			},
		},
	})
	if err != nil {
		t.Fatalf("Synthesize(unsat) error: %v", err)
	}
	if unsatRes.Status != "REFUTED" {
		t.Fatalf("unsat status = %q, want REFUTED", unsatRes.Status)
	}
}

func TestLinearEvalNoOverflow(t *testing.T) {
	val, err := LinearEval([]int64{math.MaxInt64, 1}, []int64{2})
	if err != nil {
		t.Fatalf("LinearEval error: %v", err)
	}
	want := new(big.Int).Mul(big.NewInt(math.MaxInt64), big.NewInt(2))
	want.Add(want, big.NewInt(1))
	if val.Cmp(want) != 0 {
		t.Fatalf("LinearEval = %s, want %s", val, want)
	}
}

func TestCEGISBoolSynthesis(t *testing.T) {
	// Parameterized 2-input truth-table template:
	// f(x, y) = ite(x, ite(y, p11, p10), ite(y, p01, p00))
	ttTemplate := func(p, x map[string]sat.BoolExpr) sat.BoolExpr {
		return Or(
			And(sat.BNot{X: x["x"]}, sat.BNot{X: x["y"]}, p["p00"]),
			And(sat.BNot{X: x["x"]}, x["y"], p["p01"]),
			And(x["x"], sat.BNot{X: x["y"]}, p["p10"]),
			And(x["x"], x["y"], p["p11"]),
		)
	}

	// Synthesize XOR(x, y) using SAT-based CEGIS with RUP equivalence proof.
	res, err := Synthesize(SynthSpec{
		Name: "synth_xor",
		Bool: &BoolSpec{
			InputVars: []string{"x", "y"},
			ParamVars: []string{"p00", "p01", "p10", "p11"},
			Template:  ttTemplate,
			Target:    sat.BXor{L: sat.BVar{Name: "x"}, R: sat.BVar{Name: "y"}},
		},
	})
	if err != nil {
		t.Fatalf("Synthesize(synth_xor) error: %v", err)
	}
	if res.Status != "PROVED" {
		t.Fatalf("status = %q, want PROVED (%s)", res.Status, res.Reason)
	}
	if res.ParamMap["p00"] || !res.ParamMap["p01"] || !res.ParamMap["p10"] || res.ParamMap["p11"] {
		t.Fatalf("unexpected XOR truth table params: %v", res.ParamMap)
	}
	if res.Proof == nil || !res.Proof.Verified {
		t.Fatalf("expected verified RUP proof for bool CEGIS")
	}
	if err := rup.VerifyUNSAT(res.Proof.CNF.NumVars, res.Proof.CNF.Clauses, res.Proof.RUPTrace); err != nil {
		t.Fatalf("independent rup.VerifyUNSAT failed: %v", err)
	}

	// Unsatisfiable Boolean template: conjunction/disjunction gate cannot express XOR.
	unsat, err := Synthesize(SynthSpec{
		Name: "unsat_monotone_xor",
		Bool: &BoolSpec{
			InputVars: []string{"x", "y"},
			ParamVars: []string{"useOr"},
			Template: func(p, x map[string]sat.BoolExpr) sat.BoolExpr {
				return Or(
					And(p["useOr"], sat.BOr{L: x["x"], R: x["y"]}),
					And(sat.BNot{X: p["useOr"]}, sat.BAnd{L: x["x"], R: x["y"]}),
				)
			},
			Target: sat.BXor{L: sat.BVar{Name: "x"}, R: sat.BVar{Name: "y"}},
		},
	})
	if err != nil {
		t.Fatalf("Synthesize(unsat_monotone_xor) error: %v", err)
	}
	if unsat.Status != "REFUTED" {
		t.Fatalf("status = %q, want REFUTED", unsat.Status)
	}
	if unsat.Proof == nil || !unsat.Proof.Verified {
		t.Fatalf("expected verified RUP infeasibility proof")
	}
	if err := rup.VerifyUNSAT(unsat.Proof.CNF.NumVars, unsat.Proof.CNF.Clauses, unsat.Proof.RUPTrace); err != nil {
		t.Fatalf("independent rup.VerifyUNSAT on infeasibility proof failed: %v", err)
	}

	// Oracle-only finite Boolean synthesis -> PROVED over {0,1}^2.
	oracleRes, err := Synthesize(SynthSpec{
		Name: "oracle_and",
		Bool: &BoolSpec{
			InputVars: []string{"x", "y"},
			ParamVars: []string{"p00", "p01", "p10", "p11"},
			Template:  ttTemplate,
			Oracle: func(in map[string]bool) bool {
				return in["x"] && in["y"]
			},
		},
	})
	if err != nil {
		t.Fatalf("Synthesize(oracle_and) error: %v", err)
	}
	if oracleRes.Status != "PROVED" {
		t.Fatalf("oracle status = %q, want PROVED", oracleRes.Status)
	}
	if oracleRes.ParamMap["p00"] || oracleRes.ParamMap["p01"] || oracleRes.ParamMap["p10"] || !oracleRes.ParamMap["p11"] {
		t.Fatalf("unexpected AND truth table params: %v", oracleRes.ParamMap)
	}
}

func TestValidationAndK0Induction(t *testing.T) {
	// k=0 k-induction proves a propositional invariant tautology.
	taut := System{
		Name:      "taut",
		StateVars: []string{"a"},
		Init:      sat.BVar{Name: "a"},
		Trans:     func(curr, next map[string]sat.BoolExpr) sat.BoolExpr { return sat.BIff{L: next["a"], R: curr["a"]} },
		Safe:      func(s map[string]sat.BoolExpr) sat.BoolExpr { return sat.BOr{L: s["a"], R: sat.BNot{X: s["a"]}} },
	}
	res, err := CheckKInduction(taut, 0)
	if err != nil || res.Status != "PROVED" {
		t.Fatalf("expected k=0 tautology PROVED, got res=%v err=%v", res, err)
	}

	// Unknown variable in Init must error cleanly.
	badInit := taut
	badInit.Init = sat.BVar{Name: "nonexistent"}
	if _, err := Check(badInit, 1); err == nil {
		t.Fatalf("expected error for undeclared variable in Init")
	}

	// Negative bound must error cleanly.
	if _, err := Check(MutexFixed(), -1); err == nil {
		t.Fatalf("expected error for negative bound k")
	}
}

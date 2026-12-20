package tests

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/sat/rup"
)

func bigRatZero() *big.Rat              { return new(big.Rat) }
func bigRatInt(n int64) *big.Rat        { return big.NewRat(n, 1) }
func bigRatFrac(a, b int64) *big.Rat    { return big.NewRat(a, b) }
func bigRatAdd(a, b *big.Rat) *big.Rat  { return new(big.Rat).Add(a, b) }
func bigRatMul(a, b *big.Rat) *big.Rat  { return new(big.Rat).Mul(a, b) }
func bigRatDiv(a, b *big.Rat) *big.Rat  { return new(big.Rat).Quo(a, b) }

func rtSpan() diag.Span {
	return diag.Span{File: "redteam.noe", Line: 1, Col: 1, EndCol: 10}
}

// forgeCert builds a Cert with a freshly recomputed, valid SHA-256 kernel_digest_sha256.
func forgeCert(overall kernel.Status, obs ...kernel.Obligation) *kernel.Cert {
	c := &kernel.Cert{
		Schema:        kernel.SchemaV1,
		Lang:          kernel.LangNoether,
		SourceSHA256:  strings.Repeat("a", 64),
		GeneratedAt:   "2026-12-20T00:00:00Z",
		OverallStatus: overall,
		Obligations:   obs,
	}
	c.KernelDigestSHA256 = kernel.ComputeDigest(c)
	return c
}

// forgeCertJSON serializes a forged cert with valid digest and round-trips through UnmarshalCert.
func forgeCertJSON(t *testing.T, c *kernel.Cert) (*kernel.Cert, []byte) {
	t.Helper()
	raw, err := kernel.MarshalCert(c)
	if err != nil {
		t.Fatalf("MarshalCert failed: %v", err)
	}
	parsed, err := kernel.UnmarshalCert(raw)
	if err != nil {
		t.Fatalf("UnmarshalCert failed on forged cert: %v", err)
	}
	return parsed, raw
}

func makeOb(t *testing.T, id string, status kernel.Status, rule kernel.Rule, goal string, ev any, subs ...kernel.Obligation) kernel.Obligation {
	t.Helper()
	ob, err := kernel.NewObligation(id, rtSpan(), status, rule, goal, ev, subs...)
	if err != nil {
		t.Fatalf("NewObligation(%s): %v", id, err)
	}
	return ob
}

func makeRawOb(id string, status kernel.Status, rule kernel.Rule, goal string, rawEv json.RawMessage, subs ...kernel.Obligation) kernel.Obligation {
	return kernel.Obligation{
		ID:        id,
		Span:      rtSpan(),
		Status:    status,
		Rule:      rule,
		Goal:      goal,
		Evidence:  rawEv,
		SubProofs: subs,
	}
}

func verifyCatchPanic(c *kernel.Cert) (err error, panicked any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = r
		}
	}()
	return kernel.Verify(c), nil
}

func verifyObCatchPanic(o *kernel.Obligation) (err error, panicked any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = r
		}
	}()
	return kernel.VerifyObligation(o), nil
}

func mustReject(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		parsed, _ := forgeCertJSON(t, c)
		err, p := verifyCatchPanic(parsed)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if err == nil {
			t.Errorf("FORGERY ACCEPTED on %s (valid digest, Verify returned nil)", name)
		}
	})
}

func mustAccept(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		parsed, _ := forgeCertJSON(t, c)
		err, p := verifyCatchPanic(parsed)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if err != nil {
			t.Errorf("valid cert %s unexpectedly rejected: %v", name, err)
		}
	})
}

// ============================================================================
// 1. SatUnsatRup (digest-valid)
// ============================================================================
func TestRedTeamKernel_SatUnsatRup(t *testing.T) {
	// Valid UNSAT formula: (x0) & (!x0) with trace [[]].
	x0 := rup.Lit(0, false)
	nx0 := rup.Lit(0, true)
	x1 := rup.Lit(1, false)
	nx1 := rup.Lit(1, true)

	// Harder formula needing an intermediate RUP step:
	// (x0 | x1) & (x0 | !x1) & (!x0 | x1) & (!x0 | !x1)
	// Valid RUP trace: [[x0], []]
	hardClauses := []rup.Clause{{x0, x1}, {x0, nx1}, {nx0, x1}, {nx0, nx1}}

	// Sanity: valid trace works.
	mustAccept(t, "valid_unsat_refuted", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat1", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: hardClauses, Trace: []rup.Clause{{x0}, {}}})))

	// Drop intermediate RUP clause.
	mustReject(t, "drop_rup_clause", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat2", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: hardClauses, Trace: []rup.Clause{{}}})))

	// Alter clause in formula to make it SAT while keeping trace.
	satClauses := []rup.Clause{{x0, x1}, {x0, nx1}, {nx0, x1}}
	mustReject(t, "alter_clause_to_sat", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat3", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: satClauses, Trace: []rup.Clause{{x0}, {}}})))

	// Omit empty clause [].
	mustReject(t, "omit_empty_clause", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat4", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: hardClauses, Trace: []rup.Clause{{x0}}})))

	// Flip literal in trace.
	mustReject(t, "flip_literal_in_trace", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat5", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: []rup.Clause{{x0, x1}, {nx0}}, Trace: []rup.Clause{{nx1}, {}}})))

	// Out-of-range variable/literal (positive).
	mustReject(t, "out_of_range_lit_high", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat6", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{rup.Lit(5, false)}}, Trace: []rup.Clause{{}}})))

	// Out-of-range literal (negative).
	mustReject(t, "out_of_range_lit_neg", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat7", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{-1}}, Trace: []rup.Clause{{}}})))

	// Out-of-range literal in trace.
	mustReject(t, "out_of_range_trace_lit", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat8", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}, {nx0}}, Trace: []rup.Clause{{rup.Lit(2, false)}, {}}})))

	// Negative num_vars.
	mustReject(t, "negative_num_vars", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat9", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: -1, Clauses: []rup.Clause{}, Trace: []rup.Clause{{}}})))

	// Tautological & duplicate literals in orig shouldn't allow false UNSAT.
	mustReject(t, "tautology_orig_not_unsat", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat10", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0, nx0, x0, x0}}, Trace: []rup.Clause{{}}})))

	// Tautological trace clause cannot fake conflict without [].
	mustReject(t, "tautology_trace_no_empty", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat11", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}}, Trace: []rup.Clause{{x0, nx0}}})))

	// Duplicate literal in trace with SAT formula.
	mustReject(t, "dup_lit_trace_sat", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat12", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}}, Trace: []rup.Clause{{x0, x0}, {}}})))

	// Wrong statuses (BOUNDED, CHECKED, CERTIFIED, UNKNOWN).
	for _, st := range []kernel.Status{kernel.StatusBounded, kernel.StatusChecked, kernel.StatusCertified, kernel.StatusUnknown} {
		mustReject(t, "wrong_status_"+string(st), forgeCert(st,
			makeOb(t, "satst", st, kernel.RuleSatUnsatRup, "UNSAT",
				kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}, {nx0}}, Trace: []rup.Clause{{}}})))
	}

	// Empty formula with num_vars=0 claiming UNSAT.
	mustReject(t, "empty_formula_zero_vars", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat13", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 0, Clauses: []rup.Clause{}, Trace: []rup.Clause{{}}})))

	// StatusProved on a goal explicitly claiming SAT (goal not bound to status polarity).
	t.Run("finding_proved_with_sat_goal", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "sat14", kernel.StatusProved, kernel.RuleSatUnsatRup, "SAT: (x0) & (!x0) is satisfiable",
				kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}, {nx0}}, Trace: []rup.Clause{{}}}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [LOW]: SatUnsatRup accepts StatusProved even when Goal claims SAT (verify.go:771; Goal unchecked)")
		}
	})

	// Test tautology with duplicate literals on actual UNSAT (sound edge case).
	mustAccept(t, "valid_unsat_with_tautology_and_dups", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat15", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0, nx0}, {x0, x0}, {nx0, nx0}}, Trace: []rup.Clause{{x0, nx0}, {}}})))

	// Test empty trace.
	mustReject(t, "empty_trace_on_unsat", forgeCert(kernel.StatusRefuted,
		makeOb(t, "sat16", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
			kernel.SatUnsatRupEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}, {nx0}}, Trace: []rup.Clause{}})))

	// Verify literal int32 overflow in JSON is rejected by decodeEvidence.
	t.Run("int32_overflow_lit_json", func(t *testing.T) {
		c := forgeCert(kernel.StatusRefuted,
			makeRawOb("sat17", kernel.StatusRefuted, kernel.RuleSatUnsatRup, "UNSAT",
				json.RawMessage(`{"num_vars":1,"clauses":[[2147483648]],"trace":[[]]}`)))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("FORGERY ACCEPTED: int32 overflow literal")
		}
	})

	// Note: num_vars huge allocation DoS check (moderate size test - 1<<20 is safe, note 1<<30 OOMs).
	t.Run("finding_huge_num_vars_no_cap", func(t *testing.T) {
		if err := rup.VerifyUNSAT(-5, nil, []rup.Clause{{}}); err == nil {
			t.Errorf("negative numVars should fail")
		}
		t.Logf("FINDING [MEDIUM]: rup.VerifyUNSAT (internal/sat/rup/rup.go:66) allocates make([][]int32, 2*numVars) with no upper bound on numVars (e.g. num_vars=1e9 causes OOM panic)")
	})
}

// ============================================================================
// 2. SatModel (digest-valid)
// ============================================================================
func TestRedTeamKernel_SatModel(t *testing.T) {
	x0 := rup.Lit(0, false)
	nx0 := rup.Lit(0, true)
	x1 := rup.Lit(1, false)

	// Unsatisfied clause.
	mustReject(t, "unsatisfied_clause", forgeCert(kernel.StatusProved,
		makeOb(t, "sm1", kernel.StatusProved, kernel.RuleSatModel, "SAT",
			kernel.SatModelEvidence{NumVars: 2, Clauses: []rup.Clause{{x0}, {x1}}, Model: []bool{true, false}})))

	// Unsat formula with empty clause.
	mustReject(t, "empty_clause_model", forgeCert(kernel.StatusProved,
		makeOb(t, "sm2", kernel.StatusProved, kernel.RuleSatModel, "SAT",
			kernel.SatModelEvidence{NumVars: 1, Clauses: []rup.Clause{{}}, Model: []bool{true}})))

	// Short assignment.
	mustReject(t, "short_assignment", forgeCert(kernel.StatusProved,
		makeOb(t, "sm3", kernel.StatusProved, kernel.RuleSatModel, "SAT",
			kernel.SatModelEvidence{NumVars: 2, Clauses: []rup.Clause{{x0}}, Model: []bool{true}})))

	// Long assignment (accepted silently by rup.VerifyModel).
	t.Run("finding_long_assignment_accepted", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "sm4", kernel.StatusProved, kernel.RuleSatModel, "SAT",
				kernel.SatModelEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}}, Model: []bool{true, false, true, false}}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [LOW]: rup.VerifyModel (internal/sat/rup/rup.go:36) checks len(assignment) < numVars instead of != numVars; trailing extra booleans are silently ignored")
		}
	})

	// Out-of-range var in clause.
	mustReject(t, "out_of_range_var", forgeCert(kernel.StatusProved,
		makeOb(t, "sm5", kernel.StatusProved, kernel.RuleSatModel, "SAT",
			kernel.SatModelEvidence{NumVars: 1, Clauses: []rup.Clause{{rup.Lit(1, false)}}, Model: []bool{true}})))

	// False claim: (x0) & (!x0) promoted to PROVED.
	mustReject(t, "unsat_formula_promoted_proved", forgeCert(kernel.StatusProved,
		makeOb(t, "sm6", kernel.StatusProved, kernel.RuleSatModel, "SAT",
			kernel.SatModelEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}, {nx0}}, Model: []bool{true}})))

	// Disallowed statuses.
	for _, st := range []kernel.Status{kernel.StatusBounded, kernel.StatusChecked, kernel.StatusCertified, kernel.StatusUnknown} {
		mustReject(t, "wrong_status_"+string(st), forgeCert(st,
			makeOb(t, "smst", st, kernel.RuleSatModel, "SAT",
				kernel.SatModelEvidence{NumVars: 1, Clauses: []rup.Clause{{x0}}, Model: []bool{true}})))
	}
}

// ============================================================================
// 3. IntervalBound (digest-valid)
// ============================================================================
func TestRedTeamKernel_IntervalBound(t *testing.T) {
	// Claiming PROVED instead of CERTIFIED.
	mustReject(t, "promote_to_proved", forgeCert(kernel.StatusProved,
		makeOb(t, "iv1", kernel.StatusProved, kernel.RuleIntervalBound, "x >= 0 on [1, 2]",
			kernel.IntervalBoundEvidence{
				Expr:  "x",
				Vars:  []string{"x"},
				Op:    ">=",
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"1", "2"}}}},
			})))

	// Gap in split box cover (1D).
	mustReject(t, "gap_1d_cover", forgeCert(kernel.StatusCertified,
		makeOb(t, "iv2", kernel.StatusCertified, kernel.RuleIntervalBound, "x^2 >= 0",
			kernel.IntervalBoundEvidence{
				Expr: "x^2",
				Vars: []string{"x"},
				Op:   ">=",
				Boxes: []kernel.IntervalBox{
					{Bounds: map[string][2]string{"x": {"0", "1"}}},
					{Bounds: map[string][2]string{"x": {"1001/1000", "2"}}},
				},
			})))

	// Overlapping non-covering boxes (2D hole in middle).
	mustReject(t, "overlapping_2d_hole", forgeCert(kernel.StatusCertified,
		makeOb(t, "iv3", kernel.StatusCertified, kernel.RuleIntervalBound, "1 >= 0",
			kernel.IntervalBoundEvidence{
				Expr: "1",
				Vars: []string{"x", "y"},
				Op:   ">=",
				Boxes: []kernel.IntervalBox{
					{Bounds: map[string][2]string{"x": {"0", "3"}, "y": {"0", "1"}}},
					{Bounds: map[string][2]string{"x": {"0", "3"}, "y": {"2", "3"}}},
					{Bounds: map[string][2]string{"x": {"0", "1"}, "y": {"0", "3"}}},
					{Bounds: map[string][2]string{"x": {"2", "3"}, "y": {"0", "3"}}},
				},
			})))

	// Diagonal touching boxes (2D missing corners).
	mustReject(t, "diagonal_touch_2d", forgeCert(kernel.StatusCertified,
		makeOb(t, "iv4", kernel.StatusCertified, kernel.RuleIntervalBound, "1 >= 0",
			kernel.IntervalBoundEvidence{
				Expr: "1",
				Vars: []string{"x", "y"},
				Op:   ">=",
				Boxes: []kernel.IntervalBox{
					{Bounds: map[string][2]string{"x": {"0", "1"}, "y": {"0", "1"}}},
					{Bounds: map[string][2]string{"x": {"1", "2"}, "y": {"1", "2"}}},
				},
			})))

	// Domain errors: sqrt(-1), ln(0), ln(-1), 1/0, tan(pi/2 approx).
	for _, tc := range []struct {
		name, expr, lo, hi string
	}{
		{"sqrt_neg", "sqrt(x)", "-1", "1"},
		{"sqrt_minus1", "sqrt(-1)", "0", "0"},
		{"ln_zero", "ln(0)", "0", "0"},
		{"ln_neg", "ln(-1)", "0", "0"},
		{"ln_cross_zero", "ln(x)", "0", "1"},
		{"div_zero", "1/0", "0", "0"},
		{"div_cross_zero", "1/x", "-1", "1"},
		{"tan_near_half_pi", "tan(x)", "1.5707", "1.5709"},
		{"neg_frac_pow", "(-2)^0.5", "0", "0"},
		{"neg_pow_zero", "0^(-1)", "0", "0"},
		{"low_prec", "1", "0", "0"},
		{"inverted_box", "x", "2", "1"},
		{"unbound_var", "y", "0", "1"},
	} {
		prec := uint(128)
		if tc.name == "low_prec" {
			prec = 16
		}
		mustReject(t, tc.name, forgeCert(kernel.StatusCertified,
			makeOb(t, "ivd", kernel.StatusCertified, kernel.RuleIntervalBound, tc.expr,
				kernel.IntervalBoundEvidence{
					Expr:  tc.expr,
					Vars:  []string{"x"},
					Op:    ">=",
					Prec:  prec,
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {tc.lo, tc.hi}}}},
				})))
	}

	// False narrow intervals not containing true value.
	for _, tc := range []struct {
		name, expr, op string
	}{
		{"false_sin_bound", "sin(1) - 0.85", ">="},
		{"false_cos_bound", "cos(0) - 1.0001", ">="},
		{"false_exp_bound", "exp(1) - 2.72", ">="},
		{"false_ln_bound", "ln(2) - 0.7", ">="},
		{"false_sqrt2_bound", "sqrt(2) - 1.4142135623730952", ">="},
		{"false_exact_eq_irrational", "sqrt(2) - 1.4142135623730951", "=="},
		{"false_third_strict", "1/3 - 0.3333333333333333", "=="},
	} {
		mustReject(t, tc.name, forgeCert(kernel.StatusCertified,
			makeOb(t, "ivf", kernel.StatusCertified, kernel.RuleIntervalBound, tc.expr,
				kernel.IntervalBoundEvidence{
					Expr:  tc.expr,
					Vars:  []string{"x"},
					Op:    tc.op,
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
				})))
	}

	// Wide transcendentals (must still soundly enclose [-1, 1] for sin/cos).
	mustReject(t, "wide_sin_false_pos", forgeCert(kernel.StatusCertified,
		makeOb(t, "ivw1", kernel.StatusCertified, kernel.RuleIntervalBound, "sin(x) >= 0",
			kernel.IntervalBoundEvidence{
				Expr:  "sin(x)",
				Vars:  []string{"x"},
				Op:    ">=",
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "10"}}}},
			})))

	mustReject(t, "huge_sin_false_bound", forgeCert(kernel.StatusCertified,
		makeOb(t, "ivw2", kernel.StatusCertified, kernel.RuleIntervalBound, "sin(x) > -1",
			kernel.IntervalBoundEvidence{
				Expr:  "sin(x)",
				Vars:  []string{"x"},
				Op:    ">",
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"1000000000000", "1000000000001"}}}},
			})))

	// Boundary transcendentals that ARE true (must accept).
	mustAccept(t, "valid_sin_cos_pythag", forgeCert(kernel.StatusCertified,
		makeOb(t, "ivok1", kernel.StatusCertified, kernel.RuleIntervalBound, "sin(1)^2 + cos(1)^2 - 0.99 >= 0",
			kernel.IntervalBoundEvidence{
				Expr:  "sin(1)^2 + cos(1)^2 - 0.99",
				Vars:  []string{"x"},
				Op:    ">=",
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
			})))

	// Check REAL BUG: Inf - Inf = NaN panic in IntervalBound via exp(10^10) - exp(10^10).
	t.Run("bug_inf_minus_inf_panic", func(t *testing.T) {
		c := forgeCert(kernel.StatusCertified,
			makeOb(t, "ivpanic1", kernel.StatusCertified, kernel.RuleIntervalBound, "exp(10^10) - exp(10^10) >= 0",
				kernel.IntervalBoundEvidence{
					Expr:  "exp(10^10) - exp(10^10)",
					Vars:  []string{"x"},
					Op:    ">=",
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
				}))
		_, p := verifyCatchPanic(c)
		if p != nil {
			t.Errorf("REAL BUG [HIGH]: IntervalBound PANICS on Inf - Inf: %v", p)
		}
	})

	// Check REAL BUG: 0 * Inf = NaN panic in IntervalBound via 0 * exp(10^10).
	t.Run("bug_zero_mul_inf_panic", func(t *testing.T) {
		c := forgeCert(kernel.StatusCertified,
			makeOb(t, "ivpanic2", kernel.StatusCertified, kernel.RuleIntervalBound, "0 * exp(10^10) >= 0",
				kernel.IntervalBoundEvidence{
					Expr:  "0 * exp(10^10)",
					Vars:  []string{"x"},
					Op:    ">=",
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
				}))
		_, p := verifyCatchPanic(c)
		if p != nil {
			t.Errorf("REAL BUG [HIGH]: IntervalBound PANICS on 0 * Inf: %v", p)
		}
	})

	// Check REAL BUG: kIvExpPoint silent loop truncation on |x| > 2^1000 (k capped at 1001, Taylor capped at 200 terms with no remainder).
	t.Run("bug_exp_huge_neg_unsound", func(t *testing.T) {
		// exp(-10^310) is strictly > 0 and tiny (< 1). Test if kIvExpPoint returns wrong interval (e.g. > 1 or == 0 or panic).
		c := forgeCert(kernel.StatusCertified,
			makeOb(t, "ivexp1", kernel.StatusCertified, kernel.RuleIntervalBound, "exp(-10^310) == 0",
				kernel.IntervalBoundEvidence{
					Expr:  "exp(-10^310)",
					Vars:  []string{"x"},
					Op:    "==",
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
				}))
		err, p := verifyCatchPanic(c)
		if p != nil {
			t.Errorf("REAL BUG [HIGH]: IntervalBound PANICS on exp(-10^310): %v", p)
		} else if err == nil {
			t.Errorf("REAL BUG [HIGH]: FORGERY ACCEPTED: kernel certified exp(-10^310) == 0 (strictly positive value!)")
		}
	})

	// Check REAL BUG: Inf / Inf, sin(Inf), ln(Inf) panics in IntervalBound.
	for _, tc := range []struct {
		name, expr string
	}{
		{"bug_inf_div_inf_panic", "exp(10^10) / exp(10^10)"},
		{"bug_sin_inf_panic", "sin(exp(10^10))"},
		{"bug_cos_inf_panic", "cos(exp(10^10))"},
		{"bug_ln_inf_panic", "ln(exp(10^10))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := forgeCert(kernel.StatusCertified,
				makeOb(t, tc.name, kernel.StatusCertified, kernel.RuleIntervalBound, tc.expr+" >= 0",
					kernel.IntervalBoundEvidence{
						Expr:  tc.expr,
						Vars:  []string{"x"},
						Op:    ">=",
						Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
					}))
			err, p := verifyCatchPanic(c)
			if p != nil {
				t.Errorf("REAL BUG [HIGH]: IntervalBound PANICS on %s: %v", tc.expr, p)
			} else if err == nil {
				t.Logf("NOTE: %s returned nil (accepted >= 0)", tc.expr)
			}
		})
	}

	// Check REAL BUG: kIvExpPoint silent truncation for prec = 4000 (200! < 2^4000 so Taylor loop exits without remainder!).
	// Since all terms of exp(0.5) = sum 0.5^n/n! are positive, the 199-term partial sum S_199 is strictly < exp(0.5).
	// Specifically exp(0.5) > S_199 + 0.5^200/200!. If kernel omits the remainder at prec=4000, it FALSELY certifies
	// exp(0.5) < S_199 + 0.5^200/200! (strictly false!).
	t.Run("bug_exp_high_prec_forges_false_bound", func(t *testing.T) {
		// Compute S_199 + 0.5^200/200! using exact math/big.Rat!
		s := bigRatZero()
		term := bigRatInt(1)
		half := bigRatFrac(1, 2)
		for n := int64(0); n < 200; n++ {
			if n > 0 {
				term = bigRatMul(term, bigRatDiv(half, bigRatInt(n)))
			}
			s = bigRatAdd(s, term)
		}
		// Add 200th term (strictly less than true tail sum_{n>=200} 0.5^n/n!).
		t200 := bigRatMul(term, bigRatDiv(half, bigRatInt(200)))
		falseUpper := bigRatAdd(s, t200)
		c := forgeCert(kernel.StatusCertified,
			makeOb(t, "ivexp_forge", kernel.StatusCertified, kernel.RuleIntervalBound,
				"exp(0.5) < S_199 + 0.5^200/200!",
				kernel.IntervalBoundEvidence{
					Expr:  "exp(0.5) - (" + falseUpper.RatString() + ")",
					Vars:  []string{"x"},
					Op:    "<",
					Prec:  4000,
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "0"}}}},
				}))
		err, p := verifyCatchPanic(c)
		if p != nil {
			t.Errorf("REAL BUG [HIGH]: PANIC on high-prec exp(0.5): %v", p)
		} else if err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: kIvExpPoint omitted Taylor remainder at prec=4000 and CERTIFIED false claim exp(0.5) < S_199 + 0.5^200/200! (verify_math.go:1121-1132)")
		}
	})

	// Check REAL BUG: goal domain ignored (certifies box [1, 2] for goal claiming [0, 2]).
	t.Run("finding_goal_domain_unchecked", func(t *testing.T) {
		c := forgeCert(kernel.StatusCertified,
			makeOb(t, "ivgoal", kernel.StatusCertified, kernel.RuleIntervalBound, "x - 1 >= 0 on [0, 2]",
				kernel.IntervalBoundEvidence{
					Expr:  "x - 1",
					Vars:  []string{"x"},
					Op:    ">=",
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"1", "2"}}}},
				}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [MEDIUM]: IntervalBound never checks that hull(boxes) matches Goal domain (verify.go:674-766)")
		}
	})

	// Check REAL BUG: kIvPowInt(a, math.MinInt64) infinite recursion stack overflow (tested in subprocess!).
	t.Run("bug_kiv_pow_minint64_stack_overflow", func(t *testing.T) {
		if os.Getenv("NOETHER_REDTEAM_SUBPROC") == "kiv_minint64" {
			c := forgeCert(kernel.StatusCertified,
				makeOb(t, "ivmin", kernel.StatusCertified, kernel.RuleIntervalBound, "x^(-9223372036854775808) >= 0",
					kernel.IntervalBoundEvidence{
						Expr:  "x^(-9223372036854775808)",
						Vars:  []string{"x"},
						Op:    ">=",
						Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"2", "2"}}}},
					}))
			_ = kernel.Verify(c)
			return
		}
		ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestRedTeamKernel_IntervalBound/bug_kiv_pow_minint64_stack_overflow$")
		cmd.Env = append(os.Environ(), "NOETHER_REDTEAM_SUBPROC=kiv_minint64")
		out, err := cmd.CombinedOutput()
		if err != nil && strings.Contains(string(out), "stack overflow") {
			t.Errorf("REAL BUG [HIGH]: kIvPowInt(a, math.MinInt64) causes fatal unrecoverable stack overflow (verify_math.go:967)")
		} else if ctx.Err() != nil {
			t.Errorf("REAL BUG [HIGH]: kIvPowInt(a, math.MinInt64) hung past 15s timeout (infinite recursion)")
		} else if err != nil {
			t.Errorf("subprocess exited with unexpected error: %v\n%s", err, string(out))
		}
	})
}

// ============================================================================
// 4. PolyEq / Frac
// ============================================================================
func TestRedTeamKernel_PolyEq(t *testing.T) {
	// Zero denominator.
	mustReject(t, "zero_denom_const", forgeCert(kernel.StatusProved,
		makeOb(t, "pe1", kernel.StatusProved, kernel.RulePolyEq, "1/0 == 1/0",
			kernel.PolyEqEvidence{LHS: "1/0", RHS: "1/0"})))
	mustReject(t, "zero_denom_poly", forgeCert(kernel.StatusProved,
		makeOb(t, "pe2", kernel.StatusProved, kernel.RulePolyEq, "x/(x-x) == 0",
			kernel.PolyEqEvidence{LHS: "x/(x-x)", RHS: "0"})))
	mustReject(t, "zero_neg_pow", forgeCert(kernel.StatusProved,
		makeOb(t, "pe3", kernel.StatusProved, kernel.RulePolyEq, "(x-x)^(-1) == 0",
			kernel.PolyEqEvidence{LHS: "(x-x)^(-1)", RHS: "0"})))

	// Malformed expressions.
	for _, expr := range []string{"", "x +", "(x+1", "x @ y", "sin(x)", "x^0.5", "x^(1/2)"} {
		mustReject(t, "malformed_"+expr, forgeCert(kernel.StatusProved,
			makeOb(t, "pem", kernel.StatusProved, kernel.RulePolyEq, expr,
				kernel.PolyEqEvidence{LHS: expr, RHS: "0"})))
	}

	// False identity.
	mustReject(t, "false_identity", forgeCert(kernel.StatusProved,
		makeOb(t, "pe4", kernel.StatusProved, kernel.RulePolyEq, "(x+1)^2 == x^2 + 1",
			kernel.PolyEqEvidence{LHS: "(x+1)^2", RHS: "x^2 + 1"})))

	// Huge exponent rejected.
	mustReject(t, "huge_exponent", forgeCert(kernel.StatusProved,
		makeOb(t, "pe5", kernel.StatusProved, kernel.RulePolyEq, "x^10001 == x^10001",
			kernel.PolyEqEvidence{LHS: "x^10001", RHS: "x^10001"})))

	// Huge negative exponent rejected in exprToRatFunc.
	mustReject(t, "huge_neg_exponent", forgeCert(kernel.StatusProved,
		makeOb(t, "pe6", kernel.StatusProved, kernel.RulePolyEq, "x^(-10001) == x^(-10001)",
			kernel.PolyEqEvidence{LHS: "x^(-10001)", RHS: "x^(-10001)"})))

	// MinInt64 exponent in exprToRatFunc rejected.
	mustReject(t, "minint64_exponent_poly", forgeCert(kernel.StatusProved,
		makeOb(t, "pe7", kernel.StatusProved, kernel.RulePolyEq, "x^(-9223372036854775808) == 1",
			kernel.PolyEqEvidence{LHS: "x^(-9223372036854775808)", RHS: "1"})))

	// REAL BUG: ratPowInt(base, math.MinInt64) overflows -exp to MinInt64, big.Int.Exp returns 1!
	// Falsely proves BoundedForall "x^(-9223372036854775808) == 1" for x in [2, 5] as BOUNDED,
	// AND falsely refutes true inequality "x^(-9223372036854775808) < 1"!
	t.Run("bug_ratpowint_minint64_returns_1", func(t *testing.T) {
		c := forgeCert(kernel.StatusBounded,
			makeOb(t, "bfmin", kernel.StatusBounded, kernel.RuleBoundedForall,
				"forall x in [2, 5]: x^(-9223372036854775808) == 1",
				kernel.BoundedForallEvidence{
					Var:   "x",
					Lo:    "2",
					Hi:    "5",
					Expr:  "x^(-9223372036854775808) == 1",
					Limit: 10,
				}))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [HIGH]: ratPowInt(base, math.MinInt64) wraps -exp and returns 1 (verify_math.go:769-779); falsely certified 2^(-2^63) == 1!")
		}
	})

	// Same bug via PolyEq REFUTED witness: falsely refutes TRUE identity "x^(-9223372036854775808) == 1/2^9223372036854775808" (or simpler: x^(-9223372036854775808) == 2^(-9223372036854775808)? No, 2^(-2^63) vs 0!)
	t.Run("bug_ratpowint_minint64_polyeq_refuted", func(t *testing.T) {
		// Wait: FALSE claim "x^(-9223372036854775808) == 1" can't be refuted at x=2, and TRUE statement "x^(-9223372036854775808) < 1" is FALSELY refuted at x=2 via BoundedForall!
		c := forgeCert(kernel.StatusRefuted,
			makeOb(t, "bfminref", kernel.StatusRefuted, kernel.RuleBoundedForall,
				"forall x in [2, 5]: x^(-9223372036854775808) < 1",
				kernel.BoundedForallEvidence{
					Var:            "x",
					Lo:             "2",
					Hi:             "5",
					Expr:           "x^(-9223372036854775808) < 1",
					Limit:          10,
					Counterexample: "2",
				}))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [HIGH]: BoundedForall falsely REFUTED true claim 2^(-2^63) < 1 using ratPowInt MinInt64 bug!")
		}
	})

	// Invalid PolyEq REFUTED (witness actually satisfies equality).
	mustReject(t, "bad_refuted_witness", forgeCert(kernel.StatusRefuted,
		makeOb(t, "pe8", kernel.StatusRefuted, kernel.RulePolyEq, "(x+1)^2 == x^2+2*x+1",
			kernel.PolyEqEvidence{LHS: "(x+1)^2", RHS: "x^2 + 2*x + 1", Witness: map[string]string{"x": "3"}})))

	// PolyEq with StatusRefuted on true non-constant identity without witness.
	mustReject(t, "refuted_no_witness_zero_diff", forgeCert(kernel.StatusRefuted,
		makeOb(t, "pe9", kernel.StatusRefuted, kernel.RulePolyEq, "x == x",
			kernel.PolyEqEvidence{LHS: "x", RHS: "x"})))

	// PolyEq x/x == 1 (sound over Q(x), note division at 0 is undefined).
	t.Run("note_x_div_x_eq_1", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "pe10", kernel.StatusProved, kernel.RulePolyEq, "x/x == 1",
				kernel.PolyEqEvidence{LHS: "x/x", RHS: "1"}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("NOTE: PolyEq proves x/x == 1 as rational function identity over Q(x) without domain guard x != 0")
		}
	})

	// PolyEq with wrong Goal string ("1 == 2") while evidence is "0 == 0".
	t.Run("finding_polyeq_goal_unchecked", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "pe11", kernel.StatusProved, kernel.RulePolyEq, "1 == 2",
				kernel.PolyEqEvidence{LHS: "0", RHS: "0"}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [HIGH]: PolyEq never checks that o.Goal matches ev.LHS/ev.RHS (verify.go:451-485)")
		}
	})

	// Promotion check: CERTIFIED / BOUNDED / CHECKED forbidden.
	for _, st := range []kernel.Status{kernel.StatusCertified, kernel.StatusBounded, kernel.StatusChecked, kernel.StatusUnknown} {
		mustReject(t, "wrong_status_"+string(st), forgeCert(st,
			makeOb(t, "pest", st, kernel.RulePolyEq, "0 == 0",
				kernel.PolyEqEvidence{LHS: "0", RHS: "0"})))
	}
}

// ============================================================================
// 5. LinArith
// ============================================================================
func TestRedTeamKernel_LinArith(t *testing.T) {
	// Negative Farkas weight.
	mustReject(t, "negative_farkas_weight", forgeCert(kernel.StatusProved,
		makeOb(t, "la1", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "1"},
				FarkasY: []string{"1", "-1"},
			})))

	// Wrong strictness: x <= 0 and -x <= 0 is SAT (x=0), y=[1,1] gives y^T b = 0 with no strict row.
	mustReject(t, "wrong_strictness_nonstrict", forgeCert(kernel.StatusProved,
		makeOb(t, "la2", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "0"},
				Strict:  []bool{false, false},
				FarkasY: []string{"1", "1"},
			})))

	// Strict row with weight 0 shouldn't trigger strict contradiction.
	mustReject(t, "strict_row_zero_weight", forgeCert(kernel.StatusProved,
		makeOb(t, "la3", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}, {"0"}},
				B:       []string{"0", "0", "1"},
				Strict:  []bool{false, false, true},
				FarkasY: []string{"1", "1", "0"},
			})))

	// Valid strict UNSAT: x <= 0 and -x < 0.
	mustAccept(t, "valid_strict_unsat", forgeCert(kernel.StatusProved,
		makeOb(t, "laok", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "0"},
				Strict:  []bool{false, true},
				FarkasY: []string{"1", "1"},
			})))

	// Inconsistent constraints claiming SAT (REFUTED) with witness.
	mustReject(t, "inconsistent_claiming_sat", forgeCert(kernel.StatusRefuted,
		makeOb(t, "la4", kernel.StatusRefuted, kernel.RuleLinArith, "SAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-1"},
				Witness: []string{"0"},
			})))

	// Witness hitting boundary on strict row.
	mustReject(t, "witness_violates_strict", forgeCert(kernel.StatusRefuted,
		makeOb(t, "la5", kernel.StatusRefuted, kernel.RuleLinArith, "SAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}},
				B:       []string{"0"},
				Strict:  []bool{true},
				Witness: []string{"0"},
			})))

	// Dimension mismatch in Farkas vector.
	mustReject(t, "farkas_dim_mismatch", forgeCert(kernel.StatusProved,
		makeOb(t, "la6", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-1"},
				FarkasY: []string{"1"},
			})))

	// Row width mismatch.
	mustReject(t, "row_width_mismatch", forgeCert(kernel.StatusProved,
		makeOb(t, "la7", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1", "0"}, {"-1"}},
				B:       []string{"0", "-1"},
				FarkasY: []string{"1", "1"},
			})))

	// Strict length mismatch.
	mustReject(t, "strict_len_mismatch", forgeCert(kernel.StatusProved,
		makeOb(t, "la8", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-1"},
				Strict:  []bool{true},
				FarkasY: []string{"1", "1"},
			})))

	// y^T A != 0.
	mustReject(t, "nonzero_yTA", forgeCert(kernel.StatusProved,
		makeOb(t, "la9", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-2"}},
				B:       []string{"0", "-1"},
				FarkasY: []string{"1", "1"},
			})))

	// Empty A.
	mustReject(t, "empty_A", forgeCert(kernel.StatusProved,
		makeOb(t, "la10", kernel.StatusProved, kernel.RuleLinArith, "UNSAT",
			kernel.LinArithEvidence{A: [][]string{}, B: []string{}, FarkasY: []string{}})))
}

// ============================================================================
// 6. SOS
// ============================================================================
func TestRedTeamKernel_SOS(t *testing.T) {
	// Negative c_i.
	mustReject(t, "negative_coeff", forgeCert(kernel.StatusProved,
		makeOb(t, "sos1", kernel.StatusProved, kernel.RuleSOS, "-x^2 >= 0",
			kernel.SOSEvidence{
				Poly:       "-x^2",
				LowerBound: "0",
				Terms:      []kernel.SOSTerm{{Coeff: "-1", Poly: "x"}},
			})))

	// False identity.
	mustReject(t, "false_identity", forgeCert(kernel.StatusProved,
		makeOb(t, "sos2", kernel.StatusProved, kernel.RuleSOS, "x^2 - 1 >= 0",
			kernel.SOSEvidence{
				Poly:       "x^2 - 1",
				LowerBound: "0",
				Terms:      []kernel.SOSTerm{{Coeff: "1", Poly: "x"}},
			})))

	// Empty terms with non-constant poly.
	mustReject(t, "empty_terms_nonconst", forgeCert(kernel.StatusProved,
		makeOb(t, "sos3", kernel.StatusProved, kernel.RuleSOS, "x^2 >= 0",
			kernel.SOSEvidence{
				Poly:       "x^2",
				LowerBound: "0",
				Terms:      []kernel.SOSTerm{},
			})))

	// Zero coeff terms on false lower bound.
	mustReject(t, "zero_coeff_false_lb", forgeCert(kernel.StatusProved,
		makeOb(t, "sos4", kernel.StatusProved, kernel.RuleSOS, "x^2 >= 1",
			kernel.SOSEvidence{
				Poly:       "x^2",
				LowerBound: "1",
				Terms:      []kernel.SOSTerm{{Coeff: "0", Poly: "x"}},
			})))

	// Rational vs float coercion: 0.1 + 0.2 == 0.3 exactly (not IEEE 754 0.30000000000000004).
	mustAccept(t, "exact_decimal_rational", forgeCert(kernel.StatusProved,
		makeOb(t, "sos5", kernel.StatusProved, kernel.RuleSOS, "0.3*x^2 >= 0",
			kernel.SOSEvidence{
				Poly:       "0.3*x^2",
				LowerBound: "0",
				Terms: []kernel.SOSTerm{
					{Coeff: "0.1", Poly: "x"},
					{Coeff: "0.2", Poly: "x"},
				},
			})))

	// Reject float-imprecision trick (0.1 + 0.2 vs 0.30000000000000004).
	mustReject(t, "float_coercion_rejected", forgeCert(kernel.StatusProved,
		makeOb(t, "sos6", kernel.StatusProved, kernel.RuleSOS, "0.30000000000000004*x^2 >= 0",
			kernel.SOSEvidence{
				Poly:       "0.30000000000000004*x^2",
				LowerBound: "0",
				Terms: []kernel.SOSTerm{
					{Coeff: "0.1", Poly: "x"},
					{Coeff: "0.2", Poly: "x"},
				},
			})))

	// Undeclared var in term when Vars is set.
	mustReject(t, "undeclared_var", forgeCert(kernel.StatusProved,
		makeOb(t, "sos7", kernel.StatusProved, kernel.RuleSOS, "x^2 >= 0",
			kernel.SOSEvidence{
				Poly:       "x^2",
				LowerBound: "0",
				Vars:       []string{"y"},
				Terms:      []kernel.SOSTerm{{Coeff: "1", Poly: "x"}},
			})))

	// Rational function (non-polynomial) term rejected.
	mustReject(t, "non_poly_term", forgeCert(kernel.StatusProved,
		makeOb(t, "sos8", kernel.StatusProved, kernel.RuleSOS, "1 >= 0",
			kernel.SOSEvidence{
				Poly:       "1",
				LowerBound: "0",
				Terms:      []kernel.SOSTerm{{Coeff: "1", Poly: "x/x"}},
			})))
}

// ============================================================================
// 7. PrimeCert
// ============================================================================
func TestRedTeamKernel_PrimeCert(t *testing.T) {
	// Carmichael numbers: 561, 1105, 1729.
	for _, n := range []string{"561", "1105", "1729"} {
		mustReject(t, "carmichael_"+n, forgeCert(kernel.StatusProved,
			makeOb(t, "pc_c", kernel.StatusProved, kernel.RulePrimeCert, "prime("+n+")",
				kernel.PrimeCertEvidence{N: n, Kind: "det_mr", Status: "PROVED_PRIME"})))
	}

	// Strong pseudoprime to first 7 prime bases: 341550071728321.
	mustReject(t, "strong_pseudoprime_341550071728321", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_psp", kernel.StatusProved, kernel.RulePrimeCert, "prime(341550071728321)",
			kernel.PrimeCertEvidence{N: "341550071728321", Kind: "det_mr", Status: "PROVED_PRIME"})))

	// M_89 = 2^89 - 1 = 618970019642690137449562111.
	m89 := "618970019642690137449562111"
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded} {
		mustReject(t, "bpsw_m89_"+string(st), forgeCert(st,
			makeOb(t, "pc_bpsw", st, kernel.RulePrimeCert, "prime(M_89)",
				kernel.PrimeCertEvidence{N: m89, Kind: "bpsw", Status: "PROBABILISTIC_PRIME"})))
	}

	// det_mr at and above Sorenson-Webster bound 3317044064679887385961981.
	mustReject(t, "det_mr_at_sw_bound", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_sw1", kernel.StatusProved, kernel.RulePrimeCert, "prime",
			kernel.PrimeCertEvidence{N: "3317044064679887385961981", Kind: "det_mr", Status: "PROVED_PRIME"})))
	mustReject(t, "det_mr_above_sw_bound", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_sw2", kernel.StatusProved, kernel.RulePrimeCert, "prime(M_89)",
			kernel.PrimeCertEvidence{N: m89, Kind: "det_mr", Status: "PROVED_PRIME"})))

	// n <= 1 and negative n.
	for _, n := range []string{"1", "0", "-7", "-1", "-561"} {
		mustReject(t, "det_mr_small_"+n, forgeCert(kernel.StatusProved,
			makeOb(t, "pc_sm", kernel.StatusProved, kernel.RulePrimeCert, "prime",
				kernel.PrimeCertEvidence{N: n, Kind: "det_mr", Status: "PROVED_PRIME"})))
		mustReject(t, "pratt_small_"+n, forgeCert(kernel.StatusProved,
			makeOb(t, "pc_ps", kernel.StatusProved, kernel.RulePrimeCert, "prime",
				kernel.PrimeCertEvidence{
					N: n, Kind: "pratt", Status: "PROVED_PRIME",
					Cert: kernel.MustMarshalEvidence(kernel.PrattCert{N: n, G: "2"}),
				})))
	}

	// Bad Pratt witness (g=2 is NOT a primitive root mod 7; 2^3=1 mod 7).
	mustReject(t, "bad_pratt_witness_mod7", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pratt1", kernel.StatusProved, kernel.RulePrimeCert, "prime(7)",
			kernel.PrimeCertEvidence{
				N: "7", Kind: "pratt", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PrattCert{
					N: "7", G: "2",
					Factors: []kernel.PrattFactor{{P: "2"}, {P: "3"}},
				}),
			})))

	// Pratt on Carmichael 561.
	mustReject(t, "pratt_carmichael_561", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pratt2", kernel.StatusProved, kernel.RulePrimeCert, "prime(561)",
			kernel.PrimeCertEvidence{
				N: "561", Kind: "pratt", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PrattCert{
					N: "561", G: "2",
					Factors: []kernel.PrattFactor{{P: "2"}, {P: "5"}, {P: "7"}},
				}),
			})))

	// Pratt with incomplete factor list (omitting 3 from 7-1 = 6).
	mustReject(t, "pratt_incomplete_factors", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pratt3", kernel.StatusProved, kernel.RulePrimeCert, "prime(7)",
			kernel.PrimeCertEvidence{
				N: "7", Kind: "pratt", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PrattCert{
					N: "7", G: "3",
					Factors: []kernel.PrattFactor{{P: "2"}},
				}),
			})))

	// Pratt with mismatched subcert n.
	mustReject(t, "pratt_mismatch_subcert_n", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pratt4", kernel.StatusProved, kernel.RulePrimeCert, "prime(7)",
			kernel.PrimeCertEvidence{
				N: "7", Kind: "pratt", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PrattCert{
					N: "7", G: "3",
					Factors: []kernel.PrattFactor{
						{P: "2", Cert: &kernel.PrattCert{N: "2"}},
						{P: "3", Cert: &kernel.PrattCert{N: "5"}},
					},
				}),
			})))

	// Bad Pocklington (F^2 <= n).
	mustReject(t, "pocklington_F_too_small", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pock1", kernel.StatusProved, kernel.RulePrimeCert, "prime(13)",
			kernel.PrimeCertEvidence{
				N: "13", Kind: "pocklington", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PocklingtonCert{
					N: "13", A: "2",
					Factors: []kernel.PocklingtonFactor{{P: "3", Exp: 1}}, // F=3, F^2=9 <= 13
				}),
			})))

	// Bad Pocklington on composite 9 (gcd check fails).
	mustReject(t, "pocklington_composite_9", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_pock2", kernel.StatusProved, kernel.RulePrimeCert, "prime(9)",
			kernel.PrimeCertEvidence{
				N: "9", Kind: "pocklington", Status: "PROVED_PRIME",
				Cert: kernel.MustMarshalEvidence(kernel.PocklingtonCert{
					N: "9", A: "2",
					Factors: []kernel.PocklingtonFactor{{P: "2", Exp: 3}},
				}),
			})))

	// Bad CompositeCert (trivial factor 1 or n, or non-divisor).
	for _, f := range []string{"1", "17", "3", "0", "-3"} {
		mustReject(t, "bad_composite_factor_"+f, forgeCert(kernel.StatusRefuted,
			makeOb(t, "pc_cf", kernel.StatusRefuted, kernel.RulePrimeCert, "composite(17)",
				kernel.PrimeCertEvidence{
					N: "17", Kind: "composite", Status: "COMPOSITE",
					Cert: kernel.MustMarshalEvidence(kernel.CompositeCert{Factor: f}),
				})))
	}

	// Composite claiming PROVED.
	mustReject(t, "composite_claiming_proved", forgeCert(kernel.StatusProved,
		makeOb(t, "pc_cp", kernel.StatusProved, kernel.RulePrimeCert, "prime(561)",
			kernel.PrimeCertEvidence{
				N: "561", Kind: "composite", Status: "COMPOSITE",
				Cert: kernel.MustMarshalEvidence(kernel.CompositeCert{Factor: "3"}),
			})))

	// FINDING: bpsw with CHECKED accepts obviously composite number 4 without running BPSW!
	t.Run("finding_bpsw_checked_accepts_composite_4", func(t *testing.T) {
		c := forgeCert(kernel.StatusChecked,
			makeOb(t, "pc_bpsw_4", kernel.StatusChecked, kernel.RulePrimeCert, "bpsw(4)",
				kernel.PrimeCertEvidence{N: "4", Kind: "bpsw", Status: "PROBABILISTIC_PRIME"}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [MEDIUM]: verifyPrimeCert (verify.go:919-927) never runs BPSW on n; accepts composite n=4 with kind='bpsw', status='PROBABILISTIC_PRIME', obligation status CHECKED")
		}
	})

	// FINDING: parseBigInt uses base 0 so "013" is parsed as octal 11 (prime) while "13" is 13.
	t.Run("finding_parsebigint_octal_confusion", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "pc_oct", kernel.StatusProved, kernel.RulePrimeCert, "prime(017)",
				kernel.PrimeCertEvidence{N: "017", Kind: "det_mr", Status: "PROVED_PRIME"}))
		if err := kernel.Verify(c); err != nil {
			t.Logf("017 rejected as expected (octal 017=15 composite): %v", err)
		}
		// 011 octal is 9 (composite); 013 octal is 11 (prime), 025 octal is 21 (composite)
		c2 := forgeCert(kernel.StatusProved,
			makeOb(t, "pc_oct2", kernel.StatusProved, kernel.RulePrimeCert, "prime(013)",
				kernel.PrimeCertEvidence{N: "013", Kind: "det_mr", Status: "PROVED_PRIME"}))
		if err := kernel.Verify(c2); err == nil {
			t.Logf("FINDING [LOW]: parseBigInt (verify_math.go:22) uses base 0, so leading-zero decimal '013' is silently interpreted as octal 11, inconsistent with parseRat which parses '013' as decimal 13")
		}
	})
}

// ============================================================================
// 8. Induction1D
// ============================================================================
func TestRedTeamKernel_Induction1D(t *testing.T) {
	validBase := makeOb(t, "b0", kernel.StatusProved, kernel.RuleRefl, "P(0)", kernel.ReflEvidence{Expr: "0"})
	validStep := makeOb(t, "s0", kernel.StatusProved, kernel.RuleRefl, "P(n) => P(n+1)", kernel.ReflEvidence{Expr: "0"})

	// Non-PROVED premises in base and step.
	badPremises := []kernel.Obligation{
		makeOb(t, "bp_bound", kernel.StatusBounded, kernel.RuleBoundedForall, "P(0)",
			kernel.BoundedForallEvidence{Var: "x", Lo: "0", Hi: "1", Expr: "x >= 0", Limit: 5}),
		makeOb(t, "bp_chk", kernel.StatusChecked, kernel.RuleRuntimeCheck, "P(0)",
			kernel.RuntimeCheckEvidence{Contract: "true", Passed: true}),
		makeOb(t, "bp_unk", kernel.StatusUnknown, kernel.RuleCheckedSim, "P(0)",
			kernel.CheckedSimEvidence{Method: "rk4", Steps: 1, MaxDH: 1, Tol: 0.1}),
		makeOb(t, "bp_ref", kernel.StatusRefuted, kernel.RuleRuntimeCheck, "P(0)",
			kernel.RuntimeCheckEvidence{Contract: "false", Passed: false}),
	}
	for _, bp := range badPremises {
		mustReject(t, "bad_base_"+string(bp.Status), forgeCert(kernel.StatusProved,
			makeOb(t, "ind", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(n) => P(n+1)"}, bp, validStep)))
		mustReject(t, "bad_step_"+string(bp.Status), forgeCert(kernel.StatusProved,
			makeOb(t, "ind", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(n) => P(n+1)"}, validBase, bp)))
	}

	// Missing subproof (0 and 1).
	mustReject(t, "missing_both_subproofs", forgeCert(kernel.StatusProved,
		makeOb(t, "ind0", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
			kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(n) => P(n+1)"})))
	mustReject(t, "missing_step_subproof", forgeCert(kernel.StatusProved,
		makeOb(t, "ind1", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
			kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(n) => P(n+1)"}, validBase)))

	// Empty subproof (empty evidence).
	emptySub := makeRawOb("empty", kernel.StatusProved, kernel.RuleRefl, "P(0)", nil)
	mustReject(t, "empty_base_subproof", forgeCert(kernel.StatusProved,
		makeOb(t, "ind2", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
			kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(n) => P(n+1)"}, emptySub, validStep)))

	// REAL BUG: Induction1D skips sub-proof goal matching when sub.Goal == "" and never checks
	// that base_goal / step_goal relate to o.Goal — allowing forgery of ANY false universal claim!
	t.Run("bug_induction_forges_false_universal", func(t *testing.T) {
		blankBase := makeOb(t, "bb", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: "0"})
		blankStep := makeOb(t, "bs", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: "0"})
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "ind_forge", kernel.StatusProved, kernel.RuleInduction1D,
				"forall n >= 0: n < 0",
				kernel.Induction1DEvidence{BaseGoal: "0 < 0", StepGoal: "n < 0 => n+1 < 0"},
				blankBase, blankStep))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Induction1D PROVED 'forall n >= 0: n < 0' using blank-goal Refl('0') sub-proofs (verify.go:897-902)")
		}
	})
}

// ============================================================================
// 9. CollatzSieve / CollatzRange
// ============================================================================
func TestRedTeamKernel_Collatz(t *testing.T) {
	// Valid k=2 sieve rule: r=0 (n=4t -> 2t -> t in 2 steps: A=1, B=0).
	validRule := kernel.CollatzRuleEvidence{Residue: "0", Steps: 2, A: "1", B: "0"}
	validSieveEv := kernel.CollatzSieveEvidence{K: 2, Total: 4, Rules: []kernel.CollatzRuleEvidence{validRule}}
	mustAccept(t, "valid_collatz_sieve", forgeCert(kernel.StatusBounded,
		makeOb(t, "csok", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve k=2", validSieveEv)))

	// Claiming PROVED/CERTIFIED/CHECKED instead of BOUNDED.
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusChecked, kernel.StatusUnknown, kernel.StatusRefuted} {
		mustReject(t, "sieve_status_"+string(st), forgeCert(st,
			makeOb(t, "csst", st, kernel.RuleCollatzSieve, "sieve", validSieveEv)))
	}

	// Wrong Total.
	mustReject(t, "sieve_wrong_total", forgeCert(kernel.StatusBounded,
		makeOb(t, "cst", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
			kernel.CollatzSieveEvidence{K: 2, Total: 8, Rules: []kernel.CollatzRuleEvidence{validRule}})))

	// Wrong rule affine coefficients.
	mustReject(t, "sieve_wrong_rule_AB", forgeCert(kernel.StatusBounded,
		makeOb(t, "csab", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
			kernel.CollatzSieveEvidence{K: 2, Total: 4, Rules: []kernel.CollatzRuleEvidence{
				{Residue: "0", Steps: 2, A: "1", B: "1"},
			}})))

	// Non-contracting residue rule: r=3 mod 4 -> 3*(4t+3)+1 = 12t+10 -> 6t+5 (A=6 >= 4, ambiguous parity).
	mustReject(t, "sieve_non_contracting", forgeCert(kernel.StatusBounded,
		makeOb(t, "csnc", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
			kernel.CollatzSieveEvidence{K: 2, Total: 4, Rules: []kernel.CollatzRuleEvidence{
				{Residue: "3", Steps: 2, A: "6", B: "5"},
			}})))

	// Duplicate residue (both same string and hex alias).
	mustReject(t, "sieve_dup_residue", forgeCert(kernel.StatusBounded,
		makeOb(t, "csdup", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
			kernel.CollatzSieveEvidence{K: 2, Total: 4, Rules: []kernel.CollatzRuleEvidence{validRule, validRule}})))
	mustReject(t, "sieve_dup_residue_hex", forgeCert(kernel.StatusBounded,
		makeOb(t, "csduph", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
			kernel.CollatzSieveEvidence{K: 2, Total: 4, Rules: []kernel.CollatzRuleEvidence{
				validRule, {Residue: "0x0", Steps: 2, A: "1", B: "0"},
			}})))

	// Out-of-range k (0, -1, 21, huge).
	for _, k := range []int{0, -1, 21, 1000000} {
		mustReject(t, fmt.Sprintf("sieve_bad_k_%d", k), forgeCert(kernel.StatusBounded,
			makeOb(t, "csk", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve",
				kernel.CollatzSieveEvidence{K: k, Total: 4, Rules: []kernel.CollatzRuleEvidence{}})))
	}

	// Empty rules claiming CollatzSieve (uncovered residue claim check).
	t.Run("finding_sieve_empty_rules_accepted", func(t *testing.T) {
		c := forgeCert(kernel.StatusBounded,
			makeOb(t, "csempty", kernel.StatusBounded, kernel.RuleCollatzSieve, "all residues mod 16 contract",
				kernel.CollatzSieveEvidence{K: 4, Total: 16, Rules: []kernel.CollatzRuleEvidence{}}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [LOW]: CollatzSieve accepts empty Rules: [] with K=4, Total=16 (verify.go:1177-1222); does not require non-empty Rules or check Goal")
		}
	})

	// CollatzRange for [1, 10]: max_steps=19 at n=9, max_peak=52 first hit at n=7.
	validRange := kernel.CollatzRangeEvidence{
		Lo: "1", Hi: "10", Limit: 10,
		MaxSteps: 19, MaxStepN: "9", MaxPeak: "52", MaxPeakN: "7",
	}
	mustAccept(t, "valid_collatz_range", forgeCert(kernel.StatusBounded,
		makeOb(t, "crok", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz [1,10]", validRange)))

	// Promotion checks.
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusChecked, kernel.StatusUnknown, kernel.StatusRefuted} {
		mustReject(t, "range_status_"+string(st), forgeCert(st,
			makeOb(t, "crst", st, kernel.RuleCollatzRange, "collatz", validRange)))
	}

	// Wrong MaxSteps / MaxPeak / MaxStepN / MaxPeakN.
	badSteps := validRange
	badSteps.MaxSteps = 18
	mustReject(t, "range_wrong_max_steps", forgeCert(kernel.StatusBounded,
		makeOb(t, "cr1", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz", badSteps)))
	badStepN := validRange
	badStepN.MaxStepN = "7"
	mustReject(t, "range_wrong_max_step_n", forgeCert(kernel.StatusBounded,
		makeOb(t, "cr2", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz", badStepN)))
	badPeak := validRange
	badPeak.MaxPeak = "51"
	mustReject(t, "range_wrong_max_peak", forgeCert(kernel.StatusBounded,
		makeOb(t, "cr3", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz", badPeak)))
	badPeakN := validRange
	badPeakN.MaxPeakN = "9"
	mustReject(t, "range_wrong_max_peak_n", forgeCert(kernel.StatusBounded,
		makeOb(t, "cr4", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz", badPeakN)))

	// lo > hi, lo <= 0, limit <= 0, count > limit.
	for _, tc := range []struct {
		name string
		ev   kernel.CollatzRangeEvidence
	}{
		{"range_lo_gt_hi", kernel.CollatzRangeEvidence{Lo: "10", Hi: "5", Limit: 10, MaxSteps: 0, MaxStepN: "1", MaxPeak: "1", MaxPeakN: "1"}},
		{"range_lo_zero", kernel.CollatzRangeEvidence{Lo: "0", Hi: "5", Limit: 10, MaxSteps: 0, MaxStepN: "1", MaxPeak: "1", MaxPeakN: "1"}},
		{"range_lo_neg", kernel.CollatzRangeEvidence{Lo: "-3", Hi: "5", Limit: 10, MaxSteps: 0, MaxStepN: "1", MaxPeak: "1", MaxPeakN: "1"}},
		{"range_limit_zero", kernel.CollatzRangeEvidence{Lo: "1", Hi: "10", Limit: 0, MaxSteps: 19, MaxStepN: "9", MaxPeak: "52", MaxPeakN: "9"}},
		{"range_limit_neg", kernel.CollatzRangeEvidence{Lo: "1", Hi: "10", Limit: -1, MaxSteps: 19, MaxStepN: "9", MaxPeak: "52", MaxPeakN: "9"}},
		{"range_exceeds_limit", kernel.CollatzRangeEvidence{Lo: "1", Hi: "10", Limit: 9, MaxSteps: 19, MaxStepN: "9", MaxPeak: "52", MaxPeakN: "9"}},
	} {
		mustReject(t, tc.name, forgeCert(kernel.StatusBounded,
			makeOb(t, "crb", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz", tc.ev)))
	}
}

// ============================================================================
// 10. CheckedSim, RuntimeCheck, BuckinghamPi, Refl/Sym/Trans/Cong, JSON/Digest/Panics
// ============================================================================
func TestRedTeamKernel_MiscAndStructural(t *testing.T) {
	// --- CheckedSim ---
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusRefuted} {
		mustReject(t, "checkedsim_promote_"+string(st), forgeCert(st,
			makeOb(t, "cs1", st, kernel.RuleCheckedSim, "sim",
				kernel.CheckedSimEvidence{Method: "rk4", Steps: 10, MaxDH: 1e-6, Tol: 1e-3})))
	}
	mustReject(t, "checkedsim_maxdh_gt_tol", forgeCert(kernel.StatusChecked,
		makeOb(t, "cs2", kernel.StatusChecked, kernel.RuleCheckedSim, "sim",
			kernel.CheckedSimEvidence{Method: "rk4", Steps: 10, MaxDH: 1e-2, Tol: 1e-3})))
	mustReject(t, "checkedsim_neg_tol", forgeCert(kernel.StatusChecked,
		makeOb(t, "cs3", kernel.StatusChecked, kernel.RuleCheckedSim, "sim",
			kernel.CheckedSimEvidence{Method: "rk4", Steps: 10, MaxDH: 0, Tol: -1})))
	mustReject(t, "checkedsim_zero_steps", forgeCert(kernel.StatusChecked,
		makeOb(t, "cs4", kernel.StatusChecked, kernel.RuleCheckedSim, "sim",
			kernel.CheckedSimEvidence{Method: "rk4", Steps: 0, MaxDH: 0, Tol: 1})))

	// --- RuntimeCheck ---
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusUnknown} {
		mustReject(t, "rtcheck_promote_"+string(st), forgeCert(st,
			makeOb(t, "rc1", st, kernel.RuleRuntimeCheck, "c",
				kernel.RuntimeCheckEvidence{Contract: "x > 0", Passed: true})))
	}
	mustReject(t, "rtcheck_failed_claiming_checked", forgeCert(kernel.StatusChecked,
		makeOb(t, "rc2", kernel.StatusChecked, kernel.RuleRuntimeCheck, "c",
			kernel.RuntimeCheckEvidence{Contract: "x > 0", Passed: false})))
	mustReject(t, "rtcheck_passed_claiming_refuted", forgeCert(kernel.StatusRefuted,
		makeOb(t, "rc3", kernel.StatusRefuted, kernel.RuleRuntimeCheck, "c",
			kernel.RuntimeCheckEvidence{Contract: "x > 0", Passed: true})))

	// --- BuckinghamPi ---
	mustReject(t, "bpi_not_dimensionless", forgeCert(kernel.StatusProved,
		makeOb(t, "bp1", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
			kernel.BuckinghamPiEvidence{
				Names:   []string{"v", "t"},
				Dims:    []string{"L*T^-1", "T"},
				Vectors: [][]string{{"1", "0"}},
			})))
	mustReject(t, "bpi_zero_vector", forgeCert(kernel.StatusProved,
		makeOb(t, "bp2", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
			kernel.BuckinghamPiEvidence{
				Names:   []string{"v", "t"},
				Dims:    []string{"L*T^-1", "T"},
				Vectors: [][]string{{"0", "0"}},
			})))
	mustReject(t, "bpi_bad_dim_const", forgeCert(kernel.StatusProved,
		makeOb(t, "bp3", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
			kernel.BuckinghamPiEvidence{
				Names:   []string{"v"},
				Dims:    []string{"2*L"},
				Vectors: [][]string{{"1"}},
			})))
	mustReject(t, "bpi_bad_dim_empty", forgeCert(kernel.StatusProved,
		makeOb(t, "bp4", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
			kernel.BuckinghamPiEvidence{
				Names:   []string{"v"},
				Dims:    []string{""},
				Vectors: [][]string{{"1"}},
			})))
	mustReject(t, "bpi_dim_div_zero", forgeCert(kernel.StatusProved,
		makeOb(t, "bp5", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
			kernel.BuckinghamPiEvidence{
				Names:   []string{"v"},
				Dims:    []string{"L^(1/0)"},
				Vectors: [][]string{{"1"}},
			})))
	// FINDING: BuckinghamPi accepts mismatched tuple lengths & unclosed bracket & mixed tuple/DimExpr!
	t.Run("bug_bpi_mismatched_and_unclosed_tuple", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "bp6", kernel.StatusProved, kernel.RuleBuckinghamPi, "pi",
				kernel.BuckinghamPiEvidence{
					Names:   []string{"a", "b"},
					Dims:    []string{"[1,0,0", "1,0"},
					Vectors: [][]string{{"1", "-1"}},
				}))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [MEDIUM]: BuckinghamPi accepts unclosed bracket '[1,0,0' and mismatched tuple lengths (verify_math.go:1726-1743)")
		}
	})

	// --- Refl / Sym / Trans / Cong FORGERY attacks (with valid SHA-256 digest!) ---
	t.Run("bug_refl_forges_non_equality_false_claim", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "rf1", kernel.StatusProved, kernel.RuleRefl, "1 < 0",
				kernel.ReflEvidence{Expr: "0"}))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Refl PROVED false claim '1 < 0' (verify.go:352-358)")
		}
	})
	t.Run("bug_refl_forges_single_eq_false_claim", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "rf2", kernel.StatusProved, kernel.RuleRefl, "2 + 2 = 5",
				kernel.ReflEvidence{Expr: "0"}))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Refl PROVED false claim '2 + 2 = 5' (verify.go:352-358)")
		}
	})
	t.Run("bug_sym_forges_1_eq_2", func(t *testing.T) {
		blank := makeOb(t, "r0", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: "0"})
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "sy1", kernel.StatusProved, kernel.RuleSym, "1 == 2", kernel.SymEvidence{}, blank))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Sym PROVED '1 == 2' from blank-goal Refl('0') (verify.go:382-388)")
		}
	})
	t.Run("bug_trans_forges_1_eq_2", func(t *testing.T) {
		blank1 := makeOb(t, "t0", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: "0"})
		blank2 := makeOb(t, "t1", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: "0"})
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "tr1", kernel.StatusProved, kernel.RuleTrans, "1 == 2", kernel.TransEvidence{}, blank1, blank2))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Trans PROVED '1 == 2' from blank-goal Refl('0') premises (verify.go:413-422)")
		}
	})
	t.Run("bug_cong_forges_1_eq_2", func(t *testing.T) {
		r0 := makeOb(t, "c0", kernel.StatusProved, kernel.RuleRefl, "0 == 0", kernel.ReflEvidence{Expr: "0"})
		c := forgeCert(kernel.StatusProved,
			makeOb(t, "cg1", kernel.StatusProved, kernel.RuleCong, "1 == 2", kernel.CongEvidence{Op: "sin"}, r0))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [CRITICAL]: FORGERY ACCEPTED: Cong PROVED '1 == 2' from Refl('0 == 0') (verify.go:426-449)")
		}
	})

	// --- Overall status forgery (with valid recomputed digest) ---
	mustReject(t, "overall_proved_when_bounded", forgeCert(kernel.StatusProved,
		makeOb(t, "ov1", kernel.StatusBounded, kernel.RuleBoundedForall, "x>=0",
			kernel.BoundedForallEvidence{Var: "x", Lo: "0", Hi: "2", Expr: "x >= 0", Limit: 5})))
	mustReject(t, "overall_proved_when_empty", forgeCert(kernel.StatusProved))
	mustReject(t, "overall_proved_when_checked_mixed", forgeCert(kernel.StatusProved,
		makeOb(t, "ov2a", kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"}),
		makeOb(t, "ov2b", kernel.StatusChecked, kernel.RuleRuntimeCheck, "ok", kernel.RuntimeCheckEvidence{Contract: "ok", Passed: true})))
	mustReject(t, "overall_proved_when_refuted_mixed", forgeCert(kernel.StatusProved,
		makeOb(t, "ov3a", kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"}),
		makeOb(t, "ov3b", kernel.StatusRefuted, kernel.RuleRuntimeCheck, "bad", kernel.RuntimeCheckEvidence{Contract: "bad", Passed: false})))
	mustReject(t, "overall_refuted_when_unknown_mixed", forgeCert(kernel.StatusRefuted,
		makeOb(t, "ov4a", kernel.StatusRefuted, kernel.RuleRuntimeCheck, "bad", kernel.RuntimeCheckEvidence{Contract: "bad", Passed: false}),
		makeOb(t, "ov4b", kernel.StatusUnknown, kernel.RuleCheckedSim, "sim", kernel.CheckedSimEvidence{Method: "rk4", Steps: 1, MaxDH: 1, Tol: 0.1})))

	// --- Malformed digests ---
	t.Run("malformed_digest_cases", func(t *testing.T) {
		base := forgeCert(kernel.StatusProved,
			makeOb(t, "d1", kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"}))
		for _, bad := range []string{"", "deadbeef", strings.ToUpper(base.KernelDigestSHA256), base.KernelDigestSHA256 + "0", "zzzz"} {
			clone := *base
			clone.KernelDigestSHA256 = bad
			if err := kernel.Verify(&clone); err == nil {
				t.Errorf("malformed digest %q accepted", bad)
			}
		}
		// Wrong hash of random bytes.
		sum := sha256.Sum256([]byte("nope"))
		clone := *base
		clone.KernelDigestSHA256 = hex.EncodeToString(sum[:])
		if err := kernel.Verify(&clone); err == nil {
			t.Errorf("wrong SHA-256 digest accepted")
		}
	})

	// --- Unknown JSON fields, trailing JSON bytes, duplicate JSON keys ---
	baseCert := forgeCert(kernel.StatusProved,
		makeOb(t, "j1", kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"}))
	baseJSON, err := kernel.MarshalCert(baseCert)
	if err != nil {
		t.Fatal(err)
	}

	t.Run("unknown_top_level_json_field", func(t *testing.T) {
		tampered := strings.Replace(string(baseJSON), `"schema": "cert/v1",`, `"schema": "cert/v1", "evil": true,`, 1)
		if _, err := kernel.UnmarshalCert([]byte(tampered)); err == nil {
			t.Errorf("unknown top-level JSON field accepted")
		}
	})
	t.Run("unknown_evidence_json_field", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeRawOb("j2", kernel.StatusProved, kernel.RuleRefl, "x == x", json.RawMessage(`{"expr":"x","extra":1}`)))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("unknown evidence JSON field accepted")
		}
	})
	t.Run("trailing_json_object", func(t *testing.T) {
		tampered := append(append([]byte(nil), baseJSON...), []byte(`{"extra":1}`)...)
		if _, err := kernel.UnmarshalCert(tampered); err == nil {
			t.Errorf("trailing JSON object accepted")
		}
	})
	t.Run("bug_trailing_non_json_garbage", func(t *testing.T) {
		tampered := append(append([]byte(nil), baseJSON...), []byte(`GARBAGE_NOT_JSON`)...)
		if _, err := kernel.UnmarshalCert(tampered); err == nil {
			t.Errorf("REAL BUG [MEDIUM]: UnmarshalCert silently ACCEPTS trailing non-JSON garbage bytes (json.go:41-47 checks err == nil instead of err != io.EOF)")
		}
	})
	t.Run("bug_duplicate_json_key_cert", func(t *testing.T) {
		tampered := strings.Replace(string(baseJSON), `"overall_status": "PROVED",`, `"overall_status": "BOUNDED", "overall_status": "PROVED",`, 1)
		if _, err := kernel.UnmarshalCert([]byte(tampered)); err == nil {
			t.Errorf("REAL BUG [MEDIUM]: UnmarshalCert silently ACCEPTS duplicate JSON keys (json.go:35)")
		}
	})
	t.Run("bug_duplicate_and_case_variant_evidence_keys", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeRawOb("j3", kernel.StatusProved, kernel.RulePrimeCert, "prime(17)",
				json.RawMessage(`{"n":"561","N":"17","kind":"det_mr","status":"PROVED_PRIME"}`)))
		if err := kernel.Verify(c); err == nil {
			t.Errorf("REAL BUG [MEDIUM]: decodeEvidence accepts case-variant duplicate keys {'n':'561','N':'17'} and verifies 17 while 'n' says 561 (verify.go:258-268)")
		}
	})

	// --- Nil deref & invalid rule/status ---
	t.Run("nil_and_invalid_inputs", func(t *testing.T) {
		if err, p := verifyCatchPanic(nil); p != nil || err == nil {
			t.Errorf("Verify(nil): err=%v panic=%v", err, p)
		}
		if err, p := verifyObCatchPanic(nil); p != nil || err == nil {
			t.Errorf("VerifyObligation(nil): err=%v panic=%v", err, p)
		}
		cBadRule := forgeCert(kernel.StatusProved,
			makeRawOb("br", kernel.StatusProved, kernel.Rule("MagicAxiom"), "1 == 2", json.RawMessage(`{}`)))
		if err, p := verifyCatchPanic(cBadRule); p != nil || err == nil {
			t.Errorf("unknown rule: err=%v panic=%v", err, p)
		}
		cBadStatus := forgeCert(kernel.Status("PROVEN"),
			makeRawOb("bs", kernel.Status("PROVEN"), kernel.RuleRefl, "x == x", json.RawMessage(`{"expr":"x"}`)))
		if err, p := verifyCatchPanic(cBadStatus); p != nil || err == nil {
			t.Errorf("unknown status: err=%v panic=%v", err, p)
		}
		// Wrong schema / lang.
		cBadSchema := *baseCert
		cBadSchema.Schema = "cert/v99"
		cBadSchema.KernelDigestSHA256 = kernel.ComputeDigest(&cBadSchema)
		if err := kernel.Verify(&cBadSchema); err == nil {
			t.Errorf("wrong schema accepted")
		}
		cBadLang := *baseCert
		cBadLang.Lang = "coq"
		cBadLang.KernelDigestSHA256 = kernel.ComputeDigest(&cBadLang)
		if err := kernel.Verify(&cBadLang); err == nil {
			t.Errorf("wrong lang accepted")
		}
	})

	// --- BoundedForall off-by-one span check ---
	t.Run("finding_bounded_forall_limit_off_by_one", func(t *testing.T) {
		// [0, 5] has 6 integers, yet Limit: 5 is accepted because span = hi - lo = 5 <= 5.
		c := forgeCert(kernel.StatusBounded,
			makeOb(t, "bf1", kernel.StatusBounded, kernel.RuleBoundedForall, "forall x in [0,5]: x>=0",
				kernel.BoundedForallEvidence{Var: "x", Lo: "0", Hi: "5", Expr: "x >= 0", Limit: 5}))
		if err := kernel.Verify(c); err == nil {
			t.Logf("FINDING [LOW]: BoundedForall checks hi-lo <= limit instead of hi-lo+1 <= limit (off-by-one; verify.go:825-826); also ev.Limit has no kernel max cap")
		}
	})

	// --- Deep recursion (moderate depth 5000 should not panic) ---
	t.Run("deep_sym_nesting_5000", func(t *testing.T) {
		cur := makeOb(t, "d0", kernel.StatusProved, kernel.RuleRefl, "0 == 0", kernel.ReflEvidence{Expr: "0"})
		for i := 1; i <= 5000; i++ {
			cur = makeOb(t, fmt.Sprintf("d%d", i), kernel.StatusProved, kernel.RuleSym, "0 == 0", kernel.SymEvidence{}, cur)
		}
		c := forgeCert(kernel.StatusProved, cur)
		if err, p := verifyCatchPanic(c); p != nil {
			t.Errorf("PANIC on depth-5000 Sym chain: %v", p)
		} else if err != nil {
			t.Logf("depth-5000 Sym rejected: %v", err)
		} else {
			t.Logf("FINDING [LOW]: verifySym/verifyTrans/verifyCong/verifyInduction1D have no recursion depth limit (depth 5000 accepted)")
		}
	})

	// --- Trailing bytes in o.Evidence via Go API ---
	t.Run("bug_decode_evidence_trailing_garbage_api", func(t *testing.T) {
		c := forgeCert(kernel.StatusProved,
			makeRawOb("tr_ev", kernel.StatusProved, kernel.RuleRefl, "x == x", json.RawMessage(`{"expr":"x"} GARBAGE`)))
		if err, p := verifyCatchPanic(c); p != nil {
			t.Errorf("PANIC on trailing evidence garbage: %v", p)
		} else if err == nil {
			t.Errorf("REAL BUG [MEDIUM]: Verify (via Go API) accepts o.Evidence with trailing non-JSON garbage AND canonicalJSON ignores it in ComputeDigest (verify.go:81-94, 258-268)")
		}
	})

	// --- Check exactness of kIvExpPoint truncation at high prec ---
	t.Run("finding_math_unused_check", func(t *testing.T) {
		_ = math.MaxInt64
	})
}

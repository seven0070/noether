package tests

import (
	"encoding/json"
	"fmt"
	"math"
	"strings"
	"testing"

	"noether/internal/kernel"
	"noether/internal/sat/rup"
)

// forgeCertV2 builds a cert/v2 Cert with a freshly recomputed, valid SHA-256 kernel_digest_sha256.
func forgeCertV2(overall kernel.Status, obs ...kernel.Obligation) *kernel.Cert {
	c := &kernel.Cert{
		Schema:        kernel.SchemaV2,
		Lang:          kernel.LangNoether,
		SourceSHA256:  strings.Repeat("b", 64),
		GeneratedAt:   "2026-12-20T00:00:00Z",
		OverallStatus: overall,
		Obligations:   obs,
	}
	c.KernelDigestSHA256 = kernel.ComputeDigest(c)
	return c
}

// mustRejectV2 expects Verify to reject a valid-digest cert without panicking.
func mustRejectV2(t *testing.T, name string, c *kernel.Cert) {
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

// mustRejectV2Direct expects Verify to reject an in-memory cert (for NaN/Inf floats not representable in JSON).
func mustRejectV2Direct(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		err, p := verifyCatchPanic(c)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if err == nil {
			t.Errorf("FORGERY ACCEPTED on %s (direct Verify returned nil)", name)
		}
	})
}

// probeV2Bug checks a suspected vulnerability; logs/errors clearly if accepted or panics.
func probeV2Bug(t *testing.T, name, severity, loc, desc string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		parsed, _ := forgeCertJSON(t, c)
		err, p := verifyCatchPanic(parsed)
		if p != nil {
			t.Errorf("REAL BUG [%s] PANIC at %s: %s (panic=%v)", severity, loc, desc, p)
			return
		}
		if err == nil {
			t.Errorf("REAL BUG [%s] ACCEPTED at %s: %s", severity, loc, desc)
			return
		}
		t.Logf("BLOCKED (%s): %v", name, err)
	})
}

// validReflOb returns a trivial valid Refl obligation for testing wrapper rules.
func validReflOb(t *testing.T, id, goal string) kernel.Obligation {
	t.Helper()
	return makeOb(t, id, kernel.StatusProved, kernel.RuleRefl, goal, kernel.ReflEvidence{Expr: "1"})
}

// validSmtUnsatContradiction returns a minimal valid SmtUnsat obligation proving (x) & (!x) UNSAT.
func validSmtUnsatContradiction(t *testing.T, id, goal string) kernel.Obligation {
	t.Helper()
	return makeOb(t, id, kernel.StatusProved, kernel.RuleSmtUnsat, goal, kernel.SmtUnsatEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
		Trace:   []rup.Clause{{}},
	})
}

// allV2Rules lists all 11 cert/v2 proof rules.
var allV2Rules = []kernel.Rule{
	kernel.RuleGrobnerIdeal,
	kernel.RuleNullstellensatz,
	kernel.RuleSmtUnsat,
	kernel.RuleSmtModel,
	kernel.RuleMatCert,
	kernel.RuleOdeEnclosure,
	kernel.RuleQuantumCert,
	kernel.RulePdeMonitor,
	kernel.RuleBmcCert,
	kernel.RuleSynthCert,
	kernel.RuleLoopInvariant,
}

// ============================================================================
// 1. Schema smuggling, strict JSON, trailing bytes, recursion depth DoS
// ============================================================================

func TestRedTeamV2Kernel_SchemaSmuggling(t *testing.T) {
	// Top-level smuggling: every single v2 rule inside cert/v1 MUST be rejected.
	for _, r := range allV2Rules {
		ob := makeOb(t, "smuggle-"+string(r), kernel.StatusProved, r, "smuggled", map[string]any{})
		mustRejectV2(t, "v1_toplevel_"+string(r), forgeCert(kernel.StatusProved, ob))
	}

	// Nested smuggling: every single v2 rule inside SubProofs of a v1 Trans/Induction1D rule.
	for _, r := range allV2Rules {
		var ev any
		var st kernel.Status = kernel.StatusProved
		switch r {
		case kernel.RuleGrobnerIdeal:
			ev = kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}}
		case kernel.RuleNullstellensatz:
			ev = kernel.NullstellensatzEvidence{Gens: []string{"1"}, Cofactors: []string{"1"}}
		case kernel.RuleSmtUnsat:
			ev = kernel.SmtUnsatEvidence{NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}}}
		case kernel.RuleSmtModel:
			ev = kernel.SmtModelEvidence{NumVars: 1, Clauses: []rup.Clause{{0}}, Model: []bool{true}}
		case kernel.RuleMatCert:
			ev = kernel.MatCertEvidence{Op: "solve", A: [][]string{{"1"}}, RHS: []string{"1"}, X: []string{"1"}}
		case kernel.RuleOdeEnclosure:
			st = kernel.StatusCertified
			ev = kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "1"}}, YOut: [][2]string{{"1", "1"}}, Order: 1}}}
		case kernel.RuleQuantumCert:
			ev = kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexRat", A: [][]kernel.ComplexRatEntry{{{"1", "0"}}}}
		case kernel.RulePdeMonitor:
			st = kernel.StatusChecked
			ev = kernel.PdeMonitorEvidence{Scheme: "ftcs", CFL: 0.1, CFLLimit: 0.5, MaxDiv: 0, EnergyRatio: 1, NormErr: 0, Tol: 1e-6}
		case kernel.RuleBmcCert:
			st = kernel.StatusRefuted
			ev = kernel.BmcCertEvidence{Mode: "refuted", K: 0, Init: "x == 0", Trans: "x_next == x", Safe: "x != 0", Trace: []kernel.BmcStep{{Step: 0, State: map[string]string{"x": "0"}}}}
		case kernel.RuleSynthCert:
			st = kernel.StatusBounded
			ev = kernel.SynthCertEvidence{Spec: "res == x", Candidate: "x", Mode: "bounded", Inputs: []map[string]string{{"x": "1"}}}
		case kernel.RuleLoopInvariant:
			ev = kernel.LoopInvariantEvidence{Pre: "x == 0", Cond: "x < 1", Trans: "x_next == x+1", Inv: "x >= 0", Post: "x >= 0"}
		}
		smuggled := makeOb(t, "nested-"+string(r), st, r, "1 == 1", ev)
		outer := makeOb(t, "outer", st, kernel.RuleTrans, "1 == 1", kernel.TransEvidence{},
			validReflOb(t, "p0", "1 == 1"), smuggled)
		mustRejectV2(t, "v1_nested_"+string(r), forgeCert(st, outer))
	}

	// Unknown / malformed schemas.
	for _, schema := range []string{"cert/v3", "cert/v0", "CERT/V2", "cert/v2 ", "", "v2"} {
		c := forgeCertV2(kernel.StatusProved, validReflOb(t, "r", "1 == 1"))
		c.Schema = schema
		c.KernelDigestSHA256 = kernel.ComputeDigest(c)
		mustRejectV2(t, "bad_schema_"+schema, c)
	}

	// UnmarshalCert strict JSON attacks.
	validRaw, err := kernel.MarshalCert(forgeCertV2(kernel.StatusProved,
		makeOb(t, "g1", kernel.StatusProved, kernel.RuleGrobnerIdeal, "x in <x>",
			kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}})))
	if err != nil {
		t.Fatalf("MarshalCert: %v", err)
	}
	badJSONs := map[string]string{
		"trailing_object": string(validRaw) + `{}`,
		"trailing_junk":   string(validRaw) + ` garbage`,
		"dup_key_schema":  `{"schema":"cert/v2","schema":"cert/v2","lang":"noether","overall_status":"PROVED","obligations":[],"kernel_digest_sha256":""}`,
		"case_dup_key":    `{"schema":"cert/v2","Schema":"cert/v2","lang":"noether","overall_status":"PROVED","obligations":[],"kernel_digest_sha256":""}`,
		"dup_ev_key":      `{"schema":"cert/v2","lang":"noether","source_sha256":"","generated_at":"","overall_status":"PROVED","obligations":[{"id":"g","span":{"file":"","line":0,"col":0,"end_col":0},"status":"PROVED","rule":"GrobnerIdeal","goal":"x","evidence":{"target":"x","Target":"y","gens":["x"],"cofactors":["1"]}}],"kernel_digest_sha256":""}`,
		"deep_json_array": strings.Repeat("[", 200) + strings.Repeat("]", 200),
		"deep_json_obj":   strings.Repeat(`{"a":`, 200) + "1" + strings.Repeat("}", 200),
		"unknown_field":   `{"schema":"cert/v2","lang":"noether","evil":1,"overall_status":"PROVED","obligations":[],"kernel_digest_sha256":""}`,
		"truncated":       `{"schema":"cert/v2"`,
	}
	for name, raw := range badJSONs {
		t.Run("strict_json_"+name, func(t *testing.T) {
			if c, err := kernel.UnmarshalCert([]byte(raw)); err == nil {
				if verr := kernel.Verify(c); verr == nil {
					t.Errorf("FORGERY ACCEPTED on %s", name)
				}
			}
		})
	}

	// Single case-variant key (e.g. "Schema" instead of "schema") - document Go encoding/json behavior.
	t.Run("single_case_variant_key", func(t *testing.T) {
		c := forgeCertV2(kernel.StatusProved, validReflOb(t, "r", "1 == 1"))
		b, _ := kernel.MarshalCert(c)
		mut := strings.Replace(string(b), `"schema":`, `"Schema":`, 1)
		if parsed, err := kernel.UnmarshalCert([]byte(mut)); err == nil {
			if verr := kernel.Verify(parsed); verr == nil {
				t.Logf("FINDING [LOW]: UnmarshalCert accepts single case-variant key 'Schema' (json.go:100; Go encoding/json matches field names case-insensitively when non-duplicate)")
			}
		}
	})

	// Proof nesting depth DoS (> 128 nested SubProofs).
	t.Run("proof_nesting_depth_dos", func(t *testing.T) {
		cur := validReflOb(t, "leaf", "1 == 1")
		for i := 0; i < 140; i++ {
			cur = makeOb(t, fmt.Sprintf("n%d", i), kernel.StatusProved, kernel.RuleLoopInvariant, "inv",
				kernel.LoopInvariantEvidence{Pre: "1==1", Cond: "true", Trans: "1==1", Inv: "1==1", Post: "1==1"},
				cur, validReflOb(t, fmt.Sprintf("a%d", i), "1==1"), validReflOb(t, fmt.Sprintf("b%d", i), "1==1"))
		}
		c := forgeCertV2(kernel.StatusProved, cur)
		raw, err := kernel.MarshalCert(c)
		if err != nil {
			t.Fatalf("MarshalCert: %v", err)
		}
		if _, uerr := kernel.UnmarshalCert(raw); uerr == nil {
			t.Errorf("UnmarshalCert accepted 140-deep proof nesting")
		}
		mustRejectV2Direct(t, "nested_140_direct", c)
	})

	// null evidence payload on every v2 rule must reject without panic.
	for _, r := range allV2Rules {
		ob := makeRawOb("null-"+string(r), kernel.StatusProved, r, "g", json.RawMessage(`null`))
		if r == kernel.RuleSmtModel {
			probeV2Bug(t, "null_ev_SmtModel", "MEDIUM", "verify.go:303-311 / verify_v2.go:1043-1053",
				"decodeEvidence accepts JSON null as zero-value SmtModelEvidence; rup.VerifyModel(0, nil, nil) returns nil so null evidence is ACCEPTED as PROVED!",
				forgeCertV2(kernel.StatusProved, ob))
			continue
		}
		mustRejectV2(t, "null_ev_"+string(r), forgeCertV2(kernel.StatusProved, ob))
	}
}

// ============================================================================
// 2. GrobnerIdeal
// ============================================================================

func TestRedTeamV2Kernel_GrobnerIdeal(t *testing.T) {
	bad := []struct {
		name   string
		status kernel.Status
		ev     kernel.GrobnerIdealEvidence
	}{
		{"false_cofactor", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "x^2 + 1", Gens: []string{"x"}, Cofactors: []string{"x"}}},
		{"wrong_modulus", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "1", Gens: []string{"x^2 - 1", "x - 1"}, Cofactors: []string{"1", "0"}}},
		{"g_not_in_basis", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "y", Gens: []string{"x"}, Cofactors: []string{"1"}}},
		{"empty_gens", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "1", Gens: nil, Cofactors: nil}},
		{"empty_gens_zero_target", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "0", Gens: []string{}, Cofactors: []string{}}},
		{"cofactor_count_mismatch", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x", "y"}, Cofactors: []string{"1"}}},
		{"empty_target", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "  ", Gens: []string{"x"}, Cofactors: []string{"0"}}},
		{"undeclared_var_target", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "y", Gens: []string{"y"}, Cofactors: []string{"1"}, Vars: []string{"x"}}},
		{"undeclared_var_cofactor", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "0", Gens: []string{"0"}, Cofactors: []string{"y"}, Vars: []string{"x"}}},
		{"zero_denominator", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1/0"}}},
		{"non_poly_neg_exp", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "1", Gens: []string{"x"}, Cofactors: []string{"x^-1"}}},
		{"non_poly_var_denom", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "1", Gens: []string{"x"}, Cofactors: []string{"1/x"}}},
		{"bad_syntax", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "x +", Gens: []string{"x"}, Cofactors: []string{"1"}}},
		{"degree_dos", kernel.StatusProved, kernel.GrobnerIdealEvidence{Target: "x^10001", Gens: []string{"x"}, Cofactors: []string{"x^10000"}}},
		{"wrong_status_certified", kernel.StatusCertified, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}}},
		{"wrong_status_checked", kernel.StatusChecked, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}}},
		{"wrong_status_bounded", kernel.StatusBounded, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}}},
		{"wrong_status_refuted", kernel.StatusRefuted, kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}}},
	}
	for _, tc := range bad {
		ob := makeOb(t, tc.name, tc.status, kernel.RuleGrobnerIdeal, "target in <gens>", tc.ev)
		mustRejectV2(t, tc.name, forgeCertV2(tc.status, ob))
	}

	// Probe: Goal is completely unchecked vs Target/Gens!
	forgedGoal := makeOb(t, "grobner-forged-goal", kernel.StatusProved, kernel.RuleGrobnerIdeal, "1 == 0 (FALSE!)",
		kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}})
	probeV2Bug(t, "forged_goal_unchecked", "HIGH", "verify_v2.go:103-112",
		"GrobnerIdeal accepts PROVED with arbitrary unrelated Goal ('1 == 0 (FALSE!)') using trivial x = 1*x evidence",
		forgeCertV2(kernel.StatusProved, forgedGoal))
}

// ============================================================================
// 3. Nullstellensatz
// ============================================================================

func TestRedTeamV2Kernel_Nullstellensatz(t *testing.T) {
	bad := []struct {
		name   string
		status kernel.Status
		ev     kernel.NullstellensatzEvidence
	}{
		{"false_bezout_sum", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"x", "y"}, Cofactors: []string{"1", "1"}}},
		{"non_unit_constant_2", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"2"}, Cofactors: []string{"1"}}},
		{"non_unit_constant_0", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"x^2 + 1"}, Cofactors: []string{"0"}}},
		{"empty_gens", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: nil, Cofactors: nil}},
		{"cofactor_mismatch", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"x", "1-x"}, Cofactors: []string{"1"}}},
		{"undeclared_var", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"y", "1-y"}, Cofactors: []string{"1", "1"}, Vars: []string{"x"}}},
		{"zero_denom", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"x"}, Cofactors: []string{"1/0"}}},
		{"non_poly_ratfunc", kernel.StatusProved, kernel.NullstellensatzEvidence{Gens: []string{"x"}, Cofactors: []string{"1/x"}}},
		{"wrong_status_checked", kernel.StatusChecked, kernel.NullstellensatzEvidence{Gens: []string{"x", "1-x"}, Cofactors: []string{"1", "1"}}},
	}
	for _, tc := range bad {
		ob := makeOb(t, tc.name, tc.status, kernel.RuleNullstellensatz, "1 in <gens>", tc.ev)
		mustRejectV2(t, tc.name, forgeCertV2(tc.status, ob))
	}

	forgedGoal := makeOb(t, "ns-forged-goal", kernel.StatusProved, kernel.RuleNullstellensatz, "x^2 = 0 has no root (FALSE!)",
		kernel.NullstellensatzEvidence{Gens: []string{"1"}, Cofactors: []string{"1"}})
	probeV2Bug(t, "forged_goal_unchecked", "HIGH", "verify_v2.go:114-120",
		"Nullstellensatz accepts PROVED with arbitrary unrelated Goal using trivial 1 = 1*1 evidence",
		forgeCertV2(kernel.StatusProved, forgedGoal))
}

// ============================================================================
// 4. SmtUnsat (farkas, euf, bb_split, cg_cut, bv_blast, unknown)
// ============================================================================

func TestRedTeamV2Kernel_SmtUnsat(t *testing.T) {
	// General attacks.
	mustRejectV2(t, "unknown_theory", forgeCertV2(kernel.StatusProved,
		makeOb(t, "unk", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}},
			Lemmas: []kernel.TLemma{{Theory: "strings", Clause: rup.Clause{}}},
			Trace:  []rup.Clause{{}},
		})))
	mustRejectV2(t, "status_checked", forgeCertV2(kernel.StatusChecked,
		makeOb(t, "st", kernel.StatusChecked, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "status_bounded", forgeCertV2(kernel.StatusBounded,
		makeOb(t, "st", kernel.StatusBounded, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "goal_sat_proved", forgeCertV2(kernel.StatusProved,
		makeOb(t, "gs", kernel.StatusProved, kernel.RuleSmtUnsat, "SAT: x=1", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "numvars_negative", forgeCertV2(kernel.StatusProved,
		makeOb(t, "nv", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: -1, Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "numvars_huge", forgeCertV2(kernel.StatusProved,
		makeOb(t, "nv", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1_000_001, Trace: []rup.Clause{{}},
		})))

	// Farkas attacks: atoms p0: x <= 0, p1: x >= 1.
	farkasAtoms := []kernel.SmtAtom{
		{Var: 0, Kind: "lra", Expr: "x <= 0"},
		{Var: 1, Kind: "lra", Expr: "x >= 1"},
	}
	farkasClauses := []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}}
	mustRejectV2(t, "farkas_negative_weight", forgeCertV2(kernel.StatusProved,
		makeOb(t, "fn", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2, Clauses: farkasClauses, Atoms: farkasAtoms,
			Lemmas: []kernel.TLemma{{
				Theory: "farkas", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				Farkas: &kernel.LinArithEvidence{
					A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "-1"}, FarkasY: []string{"-1", "-1"},
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	// Strictness swap: x <= 0 & x >= 0 is SAT (x=0), claiming row 0 is strict (< 0) when atom is <= 0!
	mustRejectV2(t, "farkas_strictness_swap", forgeCertV2(kernel.StatusProved,
		makeOb(t, "fs", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
			Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 0"}, {Var: 1, Kind: "lra", Expr: "x >= 0"}},
			Lemmas: []kernel.TLemma{{
				Theory: "farkas", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				Farkas: &kernel.LinArithEvidence{
					A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "0"}, Strict: []bool{true, false}, FarkasY: []string{"1", "1"},
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	// Unjustified row (x <= -1 when atom is x <= 0).
	mustRejectV2(t, "farkas_unjustified_row", forgeCertV2(kernel.StatusProved,
		makeOb(t, "fu", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
			Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 0"}, {Var: 1, Kind: "lra", Expr: "x >= 0"}},
			Lemmas: []kernel.TLemma{{
				Theory: "farkas", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				Farkas: &kernel.LinArithEvidence{
					A: [][]string{{"1"}, {"-1"}}, B: []string{"-1", "0"}, FarkasY: []string{"1", "1"},
				},
			}},
			Trace: []rup.Clause{{}},
		})))

	// EUF attacks: p0: a == b, p1: f(a) == f(c).
	eufAtoms := []kernel.SmtAtom{
		{Var: 0, Kind: "eq", Expr: "a == b"},
		{Var: 1, Kind: "eq", Expr: "f(a) == f(b)"},
		{Var: 2, Kind: "eq", Expr: "b == c"},
		{Var: 3, Kind: "eq", Expr: "a == c"},
	}
	mustRejectV2(t, "euf_bogus_cong", forgeCertV2(kernel.StatusProved,
		makeOb(t, "ec", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 4, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, true)}}, Atoms: eufAtoms,
			Lemmas: []kernel.TLemma{{
				Theory: "euf", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, false)},
				Euf: &kernel.EufProof{
					Premises: []int32{rup.Lit(0, false)},
					Steps:    []kernel.EufStep{{Kind: "cong", LHS: "f(a)", RHS: "f(c)", Func: "f"}},
					ConclLit: rup.Lit(1, false),
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "euf_broken_trans", forgeCertV2(kernel.StatusProved,
		makeOb(t, "et", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 4, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(3, true)}}, Atoms: eufAtoms,
			Lemmas: []kernel.TLemma{{
				Theory: "euf", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(3, false)},
				Euf: &kernel.EufProof{
					Premises: []int32{rup.Lit(0, false)},
					Steps: []kernel.EufStep{
						{Kind: "refl", LHS: "a", RHS: "a"},
						{Kind: "refl", LHS: "b", RHS: "b"},
						{Kind: "trans", LHS: "a", RHS: "c", From: []int{0, 1}},
					},
					ConclLit: rup.Lit(3, false),
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "euf_bogus_axiom", forgeCertV2(kernel.StatusProved,
		makeOb(t, "ea", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 4, Clauses: []rup.Clause{{rup.Lit(0, true)}}, Atoms: eufAtoms,
			Lemmas: []kernel.TLemma{{
				Theory: "euf", Clause: rup.Clause{rup.Lit(0, false)},
				Euf: &kernel.EufProof{
					Steps:    []kernel.EufStep{{Kind: "axiom", LHS: "a", RHS: "b"}},
					ConclLit: rup.Lit(0, false),
				},
			}},
			Trace: []rup.Clause{{}},
		})))

	// bb_split attacks.
	bbAtoms := []kernel.SmtAtom{
		{Var: 0, Kind: "lia", Expr: "2*x <= 1"},
		{Var: 1, Kind: "lia", Expr: "2*x >= 1"},
	}
	mustRejectV2(t, "bb_split_missing_right", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bb1", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2, IntVars: []string{"x"}, Atoms: bbAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
			Lemmas: []kernel.TLemma{{
				Theory: "bb_split", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				BBSplit: &kernel.BBSplitNode{
					Var: "x", Floor: "0",
					Left: &kernel.BBSplitNode{Farkas: &kernel.LinArithEvidence{
						A: [][]string{{"1"}, {"-2"}}, B: []string{"0", "-1"}, FarkasY: []string{"2", "1"},
					}},
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "bb_split_non_int_floor", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bb2", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2, IntVars: []string{"x"}, Atoms: bbAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
			Lemmas: []kernel.TLemma{{
				Theory: "bb_split", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				BBSplit: &kernel.BBSplitNode{
					Var: "x", Floor: "0.5",
					Left:  &kernel.BBSplitNode{Farkas: &kernel.LinArithEvidence{A: [][]string{{"1"}, {"-2"}}, B: []string{"0", "-1"}, FarkasY: []string{"2", "1"}}},
					Right: &kernel.BBSplitNode{Farkas: &kernel.LinArithEvidence{A: [][]string{{"-1"}, {"2"}}, B: []string{"-1", "1"}, FarkasY: []string{"2", "1"}}},
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "bb_split_non_int_var", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bb3", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2, IntVars: []string{}, Atoms: bbAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
			Lemmas: []kernel.TLemma{{
				Theory: "bb_split", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, true)}, Vars: []string{"x"},
				BBSplit: &kernel.BBSplitNode{
					Var: "x", Floor: "0",
					Left:  &kernel.BBSplitNode{Farkas: &kernel.LinArithEvidence{A: [][]string{{"1"}, {"-2"}}, B: []string{"0", "-1"}, FarkasY: []string{"2", "1"}}},
					Right: &kernel.BBSplitNode{Farkas: &kernel.LinArithEvidence{A: [][]string{{"-1"}, {"2"}}, B: []string{"-1", "1"}, FarkasY: []string{"2", "1"}}},
				},
			}},
			Trace: []rup.Clause{{}},
		})))

	// cg_cut attacks.
	cgAtoms := []kernel.SmtAtom{
		{Var: 0, Kind: "lia", Expr: "2*x <= 1"},
		{Var: 1, Kind: "lia", Expr: "x <= 0"},
		{Var: 2, Kind: "lia", Expr: "x <= -1"},
	}
	mustRejectV2(t, "cg_cut_non_int_coeff", forgeCertV2(kernel.StatusProved,
		makeOb(t, "cg1", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 3, IntVars: []string{"x"}, Atoms: cgAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, true)}},
			Lemmas: []kernel.TLemma{{
				Theory: "cg_cut", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, false)},
				CGCut: &kernel.CGCutProof{
					A: [][]string{{"2"}}, B: []string{"1"}, Y: []string{"1/4"},
					Vars: []string{"x"}, IntVars: []string{"x"}, CutCoeffs: []string{"1/2"}, CutRHS: "0",
				},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "cg_cut_non_floor_rhs", forgeCertV2(kernel.StatusProved,
		makeOb(t, "cg2", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 3, IntVars: []string{"x"}, Atoms: cgAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(2, true)}},
			Lemmas: []kernel.TLemma{{
				Theory: "cg_cut", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(2, false)},
				CGCut: &kernel.CGCutProof{
					A: [][]string{{"2"}}, B: []string{"1"}, Y: []string{"1/2"},
					Vars: []string{"x"}, IntVars: []string{"x"}, CutCoeffs: []string{"1"}, CutRHS: "-1",
				},
			}},
			Trace: []rup.Clause{{}},
		})))

	// REAL BUG [CRITICAL/HIGH]: cg_cut trusts attacker-supplied cg.IntVars even when ev.IntVars is EMPTY (pure LRA)!
	// Formula: 2*x <= 1 AND 2*x >= 1 (x = 1/2, SAT over R!), IntVars: [] (pure LRA).
	lraRealAtoms := []kernel.SmtAtom{
		{Var: 0, Kind: "lra", Expr: "2*x <= 1"},
		{Var: 1, Kind: "lra", Expr: "x <= 0"},
		{Var: 2, Kind: "lra", Expr: "2*x >= 1"},
	}
	cgForgeReal := makeOb(t, "cg-real-lra-forge", kernel.StatusProved, kernel.RuleSmtUnsat, "LRA 2x=1 UNSAT (FALSE!)",
		kernel.SmtUnsatEvidence{
			NumVars: 3, IntVars: []string{}, Atoms: lraRealAtoms,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(2, false)}},
			Lemmas: []kernel.TLemma{
				{
					Theory: "cg_cut", Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, false)},
					CGCut: &kernel.CGCutProof{
						A: [][]string{{"2"}}, B: []string{"1"}, Y: []string{"1/2"},
						Vars: []string{"x"}, IntVars: []string{"x"}, CutCoeffs: []string{"1"}, CutRHS: "0",
					},
				},
				{
					Theory: "farkas", Clause: rup.Clause{rup.Lit(1, true), rup.Lit(2, true)}, Vars: []string{"x"},
					Farkas: &kernel.LinArithEvidence{
						A: [][]string{{"1"}, {"-2"}}, B: []string{"0", "-1"}, FarkasY: []string{"2", "1"},
					},
				},
			},
			Trace: []rup.Clause{{rup.Lit(1, false)}, {}},
		})
	probeV2Bug(t, "cg_cut_local_int_vars_forgery", "HIGH", "verify_v2.go:810-812",
		"cg_cut trusts attacker-supplied cg.IntVars even when ev.IntVars is empty, proving SAT pure-LRA formula 2*x==1 UNSAT!",
		forgeCertV2(kernel.StatusProved, cgForgeReal))

	// bv_blast standard attacks.
	mustRejectV2(t, "bv_blast_empty_clause", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bv1", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}},
			Lemmas: []kernel.TLemma{{
				Theory:  "bv_blast",
				Clause:  rup.Clause{},
				BVBlast: &kernel.BVBlastProof{NumVars: 1, Clauses: []rup.Clause{{}}, Trace: []rup.Clause{{}}},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "bv_blast_numvars_smaller", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bv2", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2, Clauses: []rup.Clause{{0}},
			Lemmas: []kernel.TLemma{{
				Theory:  "bv_blast",
				Clause:  rup.Clause{},
				BVBlast: &kernel.BVBlastProof{NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}}},
			}},
			Trace: []rup.Clause{{}},
		})))
	mustRejectV2(t, "bv_blast_forged_base_clause", forgeCertV2(kernel.StatusProved,
		makeOb(t, "bv3", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{0}},
			Lemmas: []kernel.TLemma{{
				Theory:  "bv_blast",
				Clause:  rup.Clause{},
				BVBlast: &kernel.BVBlastProof{NumVars: 1, Clauses: []rup.Clause{{0}, {1}}, Trace: []rup.Clause{{}}},
			}},
			Trace: []rup.Clause{{}},
		})))

	// REAL BUG [CRITICAL]: bv_blast unconstrained auxiliary variable forgery proves ANY formula (even EMPTY!) UNSAT!
	bvTotalForge := makeOb(t, "bv-total-forge", kernel.StatusProved, kernel.RuleSmtUnsat, "EMPTY FORMULA IS UNSAT (FALSE!)",
		kernel.SmtUnsatEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}}, // trivially SAT: x0 = true
			Lemmas: []kernel.TLemma{{
				Theory: "bv_blast",
				Clause: rup.Clause{}, // forge the empty clause directly!
				BVBlast: &kernel.BVBlastProof{
					NumVars: 2, // fresh aux var 1 (lits 2 and 3)
					Clauses: []rup.Clause{{rup.Lit(1, false)}, {rup.Lit(1, true)}},
					Trace:   []rup.Clause{{}},
				},
			}},
			Trace: []rup.Clause{{}},
		})
	probeV2Bug(t, "bv_blast_total_unsat_forgery", "CRITICAL", "verify_v2.go:961-976",
		"bv_blast allows arbitrary clauses containing any var >= numVars with zero Tseitin/definition check; {aux} & {!aux} forges empty clause [] on ANY SAT formula!",
		forgeCertV2(kernel.StatusProved, bvTotalForge))
}

// ============================================================================
// 5. SmtModel
// ============================================================================

func TestRedTeamV2Kernel_SmtModel(t *testing.T) {
	mustRejectV2(t, "unsat_clause", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm1", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{false},
		})))
	mustRejectV2(t, "unsat_lra_atom", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm2", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			Atoms:  []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 0"}},
			RatEnv: map[string]string{"x": "1"},
		})))
	mustRejectV2(t, "euf_diseq_violated", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm3", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			Atoms:      []kernel.SmtAtom{{Var: 0, Kind: "neq", Expr: "a != b"}},
			EufClasses: [][]string{{"a", "b"}},
		})))
	mustRejectV2(t, "euf_congruence_violated", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm4", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			EufClasses: [][]string{{"a", "b"}, {"f(a)"}, {"f(b)"}},
		})))
	mustRejectV2(t, "lia_non_integer", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm5", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			IntVars: []string{"x"}, RatEnv: map[string]string{"x": "1/2"},
		})))
	mustRejectV2(t, "wrong_status_checked", forgeCertV2(kernel.StatusChecked,
		makeOb(t, "sm6", kernel.StatusChecked, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
		})))
	mustRejectV2(t, "bv_mismatch", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sm7", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			Atoms:  []kernel.SmtAtom{{Var: 0, Kind: "bv", Expr: "x == 5"}},
			RatEnv: map[string]string{"x": "4"},
		})))

	// Probe: bv atom with empty Expr is silently skipped!
	probeV2Bug(t, "bv_empty_expr_unchecked", "MEDIUM", "verify_v2.go:1165-1178",
		"SmtModel silently skips checking 'bv' atoms when Expr is empty",
		forgeCertV2(kernel.StatusProved, makeOb(t, "bv-skip", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			Atoms: []kernel.SmtAtom{{Var: 0, Kind: "bv", Expr: ""}},
		})))

	// Probe: rat_env vs euf_classes inconsistency (a=1, b=2, euf_classes=[["a","b"]], so a!=b TRUE AND f(a)==f(b) TRUE!)
	probeV2Bug(t, "rat_env_vs_euf_classes_contradiction", "HIGH", "verify_v2.go:1144-1157",
		"SmtModel allows a=1, b=2 in rat_env while equating a and b in euf_classes: a!=b AND f(a)==f(b) both verify true!",
		forgeCertV2(kernel.StatusProved, makeOb(t, "rat-euf", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 2, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}}, Model: []bool{true, true},
			Atoms: []kernel.SmtAtom{
				{Var: 0, Kind: "neq", Expr: "a != b"},
				{Var: 1, Kind: "eq", Expr: "f(a) == f(b)"},
			},
			RatEnv:     map[string]string{"a": "1", "b": "2"},
			EufClasses: [][]string{{"a", "b"}, {"f(a)", "f(b)"}},
		})))

	// Probe: lia atom with non-integer value when int_vars is omitted.
	probeV2Bug(t, "lia_atom_without_int_vars", "MEDIUM", "verify_v2.go:1127-1138",
		"SmtModel does not require variables in 'lia' atoms to be declared integer in int_vars (x=1/2 passes)",
		forgeCertV2(kernel.StatusProved, makeOb(t, "lia-no-iv", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{true},
			Atoms:  []kernel.SmtAtom{{Var: 0, Kind: "lia", Expr: "x == 1/2"}},
			RatEnv: map[string]string{"x": "1/2"},
		})))
}

// ============================================================================
// 6. MatCert (det, inv, rref, nullspace, solve, charpoly, krawczyk)
// ============================================================================

func TestRedTeamV2Kernel_MatCert(t *testing.T) {
	id2 := [][]string{{"1", "0"}, {"0", "1"}}
	sing2 := [][]string{{"1", "2"}, {"2", "4"}}
	luId2 := &kernel.MatLUWitness{P: []int{0, 1}, L: id2, U: id2}

	// det
	mustRejectV2(t, "det_wrong", forgeCertV2(kernel.StatusProved, makeOb(t, "d1", kernel.StatusProved, kernel.RuleMatCert, "det",
		kernel.MatCertEvidence{Op: "det", A: id2, Det: "2", LU: luId2})))
	mustRejectV2(t, "det_bad_perm", forgeCertV2(kernel.StatusProved, makeOb(t, "d2", kernel.StatusProved, kernel.RuleMatCert, "det",
		kernel.MatCertEvidence{Op: "det", A: id2, Det: "1", LU: &kernel.MatLUWitness{P: []int{0, 0}, L: id2, U: id2}})))
	mustRejectV2(t, "det_L_not_unit", forgeCertV2(kernel.StatusProved, makeOb(t, "d3", kernel.StatusProved, kernel.RuleMatCert, "det",
		kernel.MatCertEvidence{Op: "det", A: [][]string{{"2", "0"}, {"0", "1"}}, Det: "2", LU: &kernel.MatLUWitness{P: []int{0, 1}, L: [][]string{{"2", "0"}, {"0", "1"}}, U: id2}})))
	mustRejectV2(t, "det_U_not_upper", forgeCertV2(kernel.StatusProved, makeOb(t, "d4", kernel.StatusProved, kernel.RuleMatCert, "det",
		kernel.MatCertEvidence{Op: "det", A: [][]string{{"1", "0"}, {"1", "1"}}, Det: "1", LU: &kernel.MatLUWitness{P: []int{0, 1}, L: id2, U: [][]string{{"1", "0"}, {"1", "1"}}}})))

	// inv
	mustRejectV2(t, "inv_wrong", forgeCertV2(kernel.StatusProved, makeOb(t, "i1", kernel.StatusProved, kernel.RuleMatCert, "inv",
		kernel.MatCertEvidence{Op: "inv", A: id2, B: [][]string{{"2", "0"}, {"0", "1"}}})))
	mustRejectV2(t, "inv_singular", forgeCertV2(kernel.StatusProved, makeOb(t, "i2", kernel.StatusProved, kernel.RuleMatCert, "inv",
		kernel.MatCertEvidence{Op: "inv", A: sing2, B: id2})))
	mustRejectV2(t, "inv_non_square", forgeCertV2(kernel.StatusProved, makeOb(t, "i3", kernel.StatusProved, kernel.RuleMatCert, "inv",
		kernel.MatCertEvidence{Op: "inv", A: [][]string{{"1", "0", "0"}, {"0", "1", "0"}}, B: id2})))

	// rref
	mustRejectV2(t, "rref_bad_einv", forgeCertV2(kernel.StatusProved, makeOb(t, "r1", kernel.StatusProved, kernel.RuleMatCert, "rref",
		kernel.MatCertEvidence{Op: "rref", A: id2, E: id2, EInv: [][]string{{"2", "0"}, {"0", "1"}}, R: id2})))
	mustRejectV2(t, "rref_pivot_not_one", forgeCertV2(kernel.StatusProved, makeOb(t, "r2", kernel.StatusProved, kernel.RuleMatCert, "rref",
		kernel.MatCertEvidence{Op: "rref", A: [][]string{{"2", "0"}, {"0", "1"}}, E: id2, EInv: id2, R: [][]string{{"2", "0"}, {"0", "1"}}})))
	mustRejectV2(t, "rref_zero_above_nonzero", forgeCertV2(kernel.StatusProved, makeOb(t, "r3", kernel.StatusProved, kernel.RuleMatCert, "rref",
		kernel.MatCertEvidence{Op: "rref", A: [][]string{{"0", "0"}, {"1", "0"}}, E: id2, EInv: id2, R: [][]string{{"0", "0"}, {"1", "0"}}})))

	// nullspace
	mustRejectV2(t, "nullspace_nonzero_AN", forgeCertV2(kernel.StatusProved, makeOb(t, "n1", kernel.StatusProved, kernel.RuleMatCert, "ns",
		kernel.MatCertEvidence{Op: "nullspace", A: sing2, N: [][]string{{"1"}, {"0"}}, Pivots: []int{0}})))
	mustRejectV2(t, "nullspace_dependent", forgeCertV2(kernel.StatusProved, makeOb(t, "n2", kernel.StatusProved, kernel.RuleMatCert, "ns",
		kernel.MatCertEvidence{Op: "nullspace", A: sing2, N: [][]string{{"-2", "2"}, {"1", "-1"}}, Pivots: []int{0, 1}})))
	mustRejectV2(t, "nullspace_dup_pivot", forgeCertV2(kernel.StatusProved, makeOb(t, "n3", kernel.StatusProved, kernel.RuleMatCert, "ns",
		kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"0", "0"}, {"0", "0"}}, N: [][]string{{"1", "0"}, {"0", "1"}}, Pivots: []int{0, 0}})))

	// Probe: partial nullspace (1 vector for 2-dim nullspace of 0 matrix) accepted as PROVED!
	probeV2Bug(t, "nullspace_partial_basis", "LOW", "verify_v2.go:1641-1671",
		"MatCert nullspace accepts any linearly independent subset of null(A) without checking k == nullity(A)",
		forgeCertV2(kernel.StatusProved, makeOb(t, "ns-part", kernel.StatusProved, kernel.RuleMatCert, "full nullspace of 0",
			kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"0", "0"}, {"0", "0"}}, N: [][]string{{"1"}, {"0"}}, Pivots: []int{0}})))

	// solve
	mustRejectV2(t, "solve_wrong_x", forgeCertV2(kernel.StatusProved, makeOb(t, "s1", kernel.StatusProved, kernel.RuleMatCert, "solve",
		kernel.MatCertEvidence{Op: "solve", A: id2, RHS: []string{"1", "2"}, X: []string{"1", "3"}})))
	mustRejectV2(t, "solve_dim_mismatch", forgeCertV2(kernel.StatusProved, makeOb(t, "s2", kernel.StatusProved, kernel.RuleMatCert, "solve",
		kernel.MatCertEvidence{Op: "solve", A: id2, RHS: []string{"1"}, X: []string{"1", "2"}})))

	// charpoly (1x1 matrix A = [[2]], true charpoly lambda - 2 -> coeffs [-2, 1]).
	a1 := [][]string{{"2"}}
	luNeg2 := kernel.MatLUWitness{P: []int{0}, L: [][]string{{"1"}}, U: [][]string{{"-2"}}}
	luNeg1 := kernel.MatLUWitness{P: []int{0}, L: [][]string{{"1"}}, U: [][]string{{"-1"}}}
	mustRejectV2(t, "charpoly_dup_lambda", forgeCertV2(kernel.StatusProved, makeOb(t, "cp1", kernel.StatusProved, kernel.RuleMatCert, "cp",
		kernel.MatCertEvidence{Op: "charpoly", A: a1, Coeffs: []string{"-2", "1"}, CharEvals: []kernel.CharPolyEvalWitness{
			{Lambda: "0", LU: luNeg2}, {Lambda: "0", LU: luNeg2},
		}})))
	mustRejectV2(t, "charpoly_too_few", forgeCertV2(kernel.StatusProved, makeOb(t, "cp2", kernel.StatusProved, kernel.RuleMatCert, "cp",
		kernel.MatCertEvidence{Op: "charpoly", A: a1, Coeffs: []string{"-2", "1"}, CharEvals: []kernel.CharPolyEvalWitness{
			{Lambda: "0", LU: luNeg2},
		}})))
	mustRejectV2(t, "charpoly_non_monic", forgeCertV2(kernel.StatusProved, makeOb(t, "cp3", kernel.StatusProved, kernel.RuleMatCert, "cp",
		kernel.MatCertEvidence{Op: "charpoly", A: a1, Coeffs: []string{"-4", "2"}, CharEvals: []kernel.CharPolyEvalWitness{
			{Lambda: "0", LU: luNeg2}, {Lambda: "1", LU: luNeg1},
		}})))
	mustRejectV2(t, "charpoly_wrong_coeffs", forgeCertV2(kernel.StatusProved, makeOb(t, "cp4", kernel.StatusProved, kernel.RuleMatCert, "cp",
		kernel.MatCertEvidence{Op: "charpoly", A: a1, Coeffs: []string{"-3", "1"}, CharEvals: []kernel.CharPolyEvalWitness{
			{Lambda: "0", LU: luNeg2}, {Lambda: "1", LU: luNeg1},
		}})))

	// krawczyk (1x1 A=[1], b=[1], x=1).
	// Boundary touching: XBox=[1, 1] -> K=[1, 1] NOT strictly inside X!
	mustRejectV2(t, "krawczyk_non_strict", forgeCertV2(kernel.StatusCertified, makeOb(t, "k1", kernel.StatusCertified, kernel.RuleMatCert, "kr",
		kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"1", "1"}}})))
	mustRejectV2(t, "krawczyk_wrong_box", forgeCertV2(kernel.StatusCertified, makeOb(t, "k2", kernel.StatusCertified, kernel.RuleMatCert, "kr",
		kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"2", "3"}}})))
	mustRejectV2(t, "krawczyk_promoted_proved", forgeCertV2(kernel.StatusProved, makeOb(t, "k3", kernel.StatusProved, kernel.RuleMatCert, "kr",
		kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"0", "2"}}})))
	mustRejectV2(t, "krawczyk_inverted_iv", forgeCertV2(kernel.StatusCertified, makeOb(t, "k4", kernel.StatusCertified, kernel.RuleMatCert, "kr",
		kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"2", "0"}}})))
	mustRejectV2(t, "krawczyk_bad_prec", forgeCertV2(kernel.StatusCertified, makeOb(t, "k5", kernel.StatusCertified, kernel.RuleMatCert, "kr",
		kernel.MatCertEvidence{Op: "krawczyk", Prec: 16, AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"0", "2"}}})))

	// Unknown op & huge matrix DoS (257x257).
	mustRejectV2(t, "unknown_op", forgeCertV2(kernel.StatusProved, makeOb(t, "u", kernel.StatusProved, kernel.RuleMatCert, "u",
		kernel.MatCertEvidence{Op: "eigen", A: id2})))
	bigMat := make([][]string, 257)
	for i := range bigMat {
		bigMat[i] = make([]string, 257)
		for j := range bigMat[i] {
			bigMat[i][j] = "0"
		}
	}
	mustRejectV2(t, "huge_matrix_257", forgeCertV2(kernel.StatusProved, makeOb(t, "hm", kernel.StatusProved, kernel.RuleMatCert, "det",
		kernel.MatCertEvidence{Op: "det", A: bigMat, Det: "0"})))
}

// ============================================================================
// 7. OdeEnclosure
// ============================================================================

func TestRedTeamV2Kernel_OdeEnclosure(t *testing.T) {
	// Status promotion (must be CERTIFIED only).
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusChecked, kernel.StatusBounded, kernel.StatusRefuted, kernel.StatusUnknown} {
		mustRejectV2(t, "status_"+string(st), forgeCertV2(st, makeOb(t, "ode-st", st, kernel.RuleOdeEnclosure, "ode",
			kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{
				{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "1"}}, YOut: [][2]string{{"1", "1"}}, Order: 1},
			}})))
	}
	// Time gap between step 0 and step 1.
	mustRejectV2(t, "time_gap", forgeCertV2(kernel.StatusCertified, makeOb(t, "g", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"1"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "1"}}, YOut: [][2]string{{"1", "1"}}, Order: 1},
			{T0: [2]string{"2", "2"}, T1: [2]string{"3", "3"}, YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "2"}}, YOut: [][2]string{{"2", "2"}}, Order: 1},
		}})))
	// Invalid y_hull (does not enclose y_in + h*f).
	mustRejectV2(t, "bad_y_hull", forgeCertV2(kernel.StatusCertified, makeOb(t, "yh", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"1"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "1/2"}}, YOut: [][2]string{{"0", "1/2"}}, Order: 1},
		}})))
	// Fake/too-narrow y_out.
	mustRejectV2(t, "narrow_y_out", forgeCertV2(kernel.StatusCertified, makeOb(t, "yo", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"1"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "1"}}, YOut: [][2]string{{"0", "1/2"}}, Order: 1},
		}})))
	// Inverted interval & non-finite string.
	mustRejectV2(t, "inverted_interval", forgeCertV2(kernel.StatusCertified, makeOb(t, "inv", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"2", "1"}}, YHull: [][2]string{{"1", "2"}}, YOut: [][2]string{{"1", "2"}}, Order: 1},
		}})))
	mustRejectV2(t, "nan_time", forgeCertV2(kernel.StatusCertified, makeOb(t, "nan", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"NaN", "NaN"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "0"}}, YOut: [][2]string{{"0", "0"}}, Order: 1},
		}})))
	mustRejectV2(t, "inf_y", forgeCertV2(kernel.StatusCertified, makeOb(t, "inf", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "Inf"}}, YHull: [][2]string{{"0", "Inf"}}, YOut: [][2]string{{"0", "Inf"}}, Order: 1},
		}})))
	mustRejectV2(t, "backward_time", forgeCertV2(kernel.StatusCertified, makeOb(t, "bw", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"0"}, Steps: []kernel.OdeStepEvidence{
			{T0: [2]string{"2", "2"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "0"}}, YOut: [][2]string{{"0", "0"}}, Order: 1},
		}})))

	// REAL BUG [HIGH]: Overlapping intervals t0=[0,1], t1=[1/2, 3/2] omit negative step lengths [-1/2, 0]!
	// For y' = 1, y(t_start=1)=0, true solution at t_end=1/2 is y(1/2) = -1/2, EXCLUDED by y_out = [0, 3/2]!
	odeOverlap := makeOb(t, "ode-overlap", kernel.StatusCertified, kernel.RuleOdeEnclosure, "y(1/2) in [0, 3/2] (FALSE, true is -1/2!)",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"1"}, Steps: []kernel.OdeStepEvidence{
			{
				T0: [2]string{"0", "1"}, T1: [2]string{"1/2", "3/2"},
				YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "3/2"}}, YOut: [][2]string{{"0", "3/2"}}, Order: 1,
			},
		}})
	probeV2Bug(t, "overlapping_t0_t1_excludes_true_solution", "HIGH", "verify_v2.go:2219-2252",
		"OdeEnclosure allows t1.lo < t0.hi while setting h0=[0, t1.hi-t0.lo] and tSpan=[t0.lo, t1.hi], excluding backward solution y(0.5)=-0.5 from y_out=[0, 1.5]!",
		forgeCertV2(kernel.StatusCertified, odeOverlap))
	// Even worse: t1.hi < t0.hi drops part of t0 from tSpan!
	odeOverlapDrop := makeOb(t, "ode-overlap-drop", kernel.StatusCertified, kernel.RuleOdeEnclosure, "y(1/2) in [0, 1/4] (FALSE, true is -3/8!)",
		kernel.OdeEnclosureEvidence{Vars: []string{"y"}, RHS: []string{"t"}, Steps: []kernel.OdeStepEvidence{
			{
				T0: [2]string{"0", "1"}, T1: [2]string{"1/2", "1/2"},
				YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "1/4"}}, YOut: [][2]string{{"0", "1/4"}}, Order: 1,
			},
		}})
	probeV2Bug(t, "tSpan_drops_t0_hi", "HIGH", "verify_v2.go:2250",
		"OdeEnclosure sets tSpan=[t0.lo, t1.hi] even when t1.hi < t0.hi, dropping (t1.hi, t0.hi] from Picard-Lindelof check!",
		forgeCertV2(kernel.StatusCertified, odeOverlapDrop))
}

// ============================================================================
// 8. QuantumCert
// ============================================================================

func TestRedTeamV2Kernel_QuantumCert(t *testing.T) {
	id2c := [][]kernel.ComplexRatEntry{{{"1", "0"}, {"0", "0"}}, {{"0", "0"}, {"1", "0"}}}
	nonUnit := [][]kernel.ComplexRatEntry{{{"2", "0"}, {"0", "0"}}, {{"0", "0"}, {"1", "0"}}}
	sx := [][]kernel.ComplexRatEntry{{{"0", "0"}, {"1", "0"}}, {{"1", "0"}, {"0", "0"}}}
	sy := [][]kernel.ComplexRatEntry{{{"0", "0"}, {"0", "-1"}}, {{"0", "1"}, {"0", "0"}}}

	// float64 / ComplexFloat trying PROVED or CERTIFIED must be rejected.
	for _, mode := range []string{"float64", "ComplexFloat"} {
		for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified} {
			mustRejectV2(t, mode+"_promote_"+string(st), forgeCertV2(st, makeOb(t, "qp", st, kernel.RuleQuantumCert, "u",
				kernel.QuantumCertEvidence{Kind: "unitary", Mode: mode, A: id2c, Tol: 1e-9})))
		}
	}
	// Non-unitary, unnormalized state, wrong commutator, violated Heisenberg, NaN/Inf.
	mustRejectV2(t, "float64_non_unitary", forgeCertV2(kernel.StatusChecked, makeOb(t, "qu", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: nonUnit, Tol: 1e-9})))
	mustRejectV2(t, "float64_unnormalized", forgeCertV2(kernel.StatusChecked, makeOb(t, "qn", kernel.StatusChecked, kernel.RuleQuantumCert, "h",
		kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "float64", A: sx, B: sy, Psi: []kernel.ComplexRatEntry{{"2", "0"}, {"0", "0"}}, Tol: 1e-9})))
	mustRejectV2(t, "float64_wrong_commutator", forgeCertV2(kernel.StatusChecked, makeOb(t, "qc", kernel.StatusChecked, kernel.RuleQuantumCert, "c",
		kernel.QuantumCertEvidence{Kind: "commutator", Mode: "float64", A: sx, B: sy, C: id2c, Tol: 1e-9})))
	mustRejectV2(t, "rat_wrong_commutator", forgeCertV2(kernel.StatusProved, makeOb(t, "qrc", kernel.StatusProved, kernel.RuleQuantumCert, "c",
		kernel.QuantumCertEvidence{Kind: "commutator", Mode: "ComplexRat", A: sx, B: sy, C: id2c})))
	mustRejectV2(t, "rat_unnormalized", forgeCertV2(kernel.StatusProved, makeOb(t, "qrn", kernel.StatusProved, kernel.RuleQuantumCert, "h",
		kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexRat", A: sx, B: sy, Psi: []kernel.ComplexRatEntry{{"1", "0"}, {"1", "0"}}})))
	mustRejectV2(t, "float64_nan_entry", forgeCertV2(kernel.StatusChecked, makeOb(t, "qnan", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: [][]kernel.ComplexRatEntry{{{"NaN", "0"}}}, Tol: 1e-9})))
	mustRejectV2(t, "float64_inf_entry", forgeCertV2(kernel.StatusChecked, makeOb(t, "qinf", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: [][]kernel.ComplexRatEntry{{{"+Inf", "0"}}}, Tol: 1e-9})))
	// Raw JSON NaN/Inf tokens must be rejected by strict JSON decoder.
	for _, tok := range []string{"NaN", "Infinity", "-Infinity"} {
		raw := fmt.Sprintf(`{"kind":"unitary","mode":"float64","a":[[["1","0"],["0","0"]],[["0","0"],["1","0"]]],"tol":%s}`, tok)
		mustRejectV2Direct(t, "float64_raw_json_tol_"+tok, forgeCertV2(kernel.StatusChecked,
			makeRawOb("qnt-"+tok, kernel.StatusChecked, kernel.RuleQuantumCert, "u", json.RawMessage(raw))))
	}
	mustRejectV2(t, "float64_zero_tol", forgeCertV2(kernel.StatusChecked, makeOb(t, "qzt", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: id2c, Tol: 0})))
	mustRejectV2(t, "unknown_mode", forgeCertV2(kernel.StatusChecked, makeOb(t, "qum", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "double", A: id2c, Tol: 1e-9})))

	// REAL BUG [HIGH]: float64 commutator overflow yields NaN; `NaN > mx` is false so mx stays 0.0 <= tol!
	// Claims [[1e200]] * [[1e200]] - [[1e200]] * [[1e200]] == [[999999]] (FALSE! True commutator is 0!).
	huge := [][]kernel.ComplexRatEntry{{{"1e200", "0"}}}
	fakeC := [][]kernel.ComplexRatEntry{{{"999999", "0"}}}
	commNaN := makeOb(t, "q-comm-nan", kernel.StatusChecked, kernel.RuleQuantumCert, "[1e200, 1e200] == 999999 (FALSE!)",
		kernel.QuantumCertEvidence{Kind: "commutator", Mode: "float64", A: huge, B: huge, C: fakeC, Tol: 1e-12})
	probeV2Bug(t, "float64_commutator_nan_bypass", "HIGH", "verify_v2.go:3142",
		"cf64Abs((+Inf - +Inf) - 999999) == NaN; `d > mx` is false so mx stays 0.0 <= tol and FALSE commutator is accepted as CHECKED!",
		forgeCertV2(kernel.StatusChecked, commNaN))

	// REAL BUG [HIGH]: float64 heisenberg overflow yields NaN lhs, holds=false -> accepts StatusRefuted for TRUE Heisenberg theorem!
	sxHuge := [][]kernel.ComplexRatEntry{{{"0", "0"}, {"1e200", "0"}}, {{"1e200", "0"}, {"0", "0"}}}
	syHuge := [][]kernel.ComplexRatEntry{{{"0", "0"}, {"0", "-1e200"}}, {{"0", "1e200"}, {"0", "0"}}}
	invSqrt2 := fmt.Sprintf("%.17g", 1.0/math.Sqrt2)
	psiPlus := []kernel.ComplexRatEntry{{invSqrt2, "0"}, {invSqrt2, "0"}}
	heisNaN := makeOb(t, "q-heis-nan", kernel.StatusRefuted, kernel.RuleQuantumCert, "Heisenberg violated (IMPOSSIBLE!)",
		kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "float64", A: sxHuge, B: syHuge, Psi: psiPlus, Tol: 1e-12})
	probeV2Bug(t, "float64_heisenberg_nan_false_refute", "HIGH", "verify_v2.go:3177-3197",
		"expA2 - expA*expA overflows to +Inf - +Inf = NaN, so holds=false and TRUE Heisenberg uncertainty principle is accepted as REFUTED!",
		forgeCertV2(kernel.StatusRefuted, heisNaN))
}

// ============================================================================
// 9. PdeMonitor
// ============================================================================

func TestRedTeamV2Kernel_PdeMonitor(t *testing.T) {
	validPde := kernel.PdeMonitorEvidence{
		Scheme: "taylor_green_2d", CFL: 0.2, CFLLimit: 0.5, MaxDiv: 1e-10, EnergyRatio: 0.99, NormErr: 1e-10, Tol: 1e-6,
	}
	for _, st := range []kernel.Status{kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusRefuted, kernel.StatusUnknown} {
		mustRejectV2(t, "status_"+string(st), forgeCertV2(st, makeOb(t, "ps", st, kernel.RulePdeMonitor, "pde", validPde)))
	}
	cases := []struct {
		name string
		mod  func(*kernel.PdeMonitorEvidence)
	}{
		{"cfl_over_limit", func(e *kernel.PdeMonitorEvidence) { e.CFL = 0.51 }},
		{"cfl_negative", func(e *kernel.PdeMonitorEvidence) { e.CFL = -0.1 }},
		{"cfl_limit_zero", func(e *kernel.PdeMonitorEvidence) { e.CFLLimit = 0 }},
		{"neg_energy", func(e *kernel.PdeMonitorEvidence) { e.EnergyRatio = -0.01 }},
		{"energy_over_1_plus_tol", func(e *kernel.PdeMonitorEvidence) { e.EnergyRatio = 1.0 + 1e-5 }},
		{"neg_max_div", func(e *kernel.PdeMonitorEvidence) { e.MaxDiv = -1e-12 }},
		{"max_div_over_tol", func(e *kernel.PdeMonitorEvidence) { e.MaxDiv = 1e-5 }},
		{"neg_norm_err", func(e *kernel.PdeMonitorEvidence) { e.NormErr = -1e-12 }},
		{"norm_err_over_tol", func(e *kernel.PdeMonitorEvidence) { e.NormErr = 1e-5 }},
		{"zero_tol", func(e *kernel.PdeMonitorEvidence) { e.Tol = 0 }},
		{"empty_scheme", func(e *kernel.PdeMonitorEvidence) { e.Scheme = "  " }},
	}
	for _, tc := range cases {
		ev := validPde
		tc.mod(&ev)
		mustRejectV2(t, tc.name, forgeCertV2(kernel.StatusChecked, makeOb(t, tc.name, kernel.StatusChecked, kernel.RulePdeMonitor, "pde", ev)))
	}
	// Raw JSON NaN/Inf tokens must be rejected by strict JSON decoder.
	for _, field := range []string{"cfl", "cfl_limit", "max_div", "energy_ratio", "norm_err", "tol"} {
		for _, tok := range []string{"NaN", "Infinity", "-Infinity"} {
			vals := map[string]string{
				"cfl": "0.1", "cfl_limit": "0.5", "max_div": "0", "energy_ratio": "1", "norm_err": "0", "tol": "1e-6",
			}
			vals[field] = tok
			raw := fmt.Sprintf(`{"scheme":"s","cfl":%s,"cfl_limit":%s,"max_div":%s,"energy_ratio":%s,"norm_err":%s,"tol":%s}`,
				vals["cfl"], vals["cfl_limit"], vals["max_div"], vals["energy_ratio"], vals["norm_err"], vals["tol"])
			mustRejectV2Direct(t, "raw_json_"+field+"_"+tok, forgeCertV2(kernel.StatusChecked,
				makeRawOb("pde-"+field+"-"+tok, kernel.StatusChecked, kernel.RulePdeMonitor, "pde", json.RawMessage(raw))))
		}
	}
}

// ============================================================================
// 10. BmcCert
// ============================================================================

func TestRedTeamV2Kernel_BmcCert(t *testing.T) {
	// refuted attacks
	mustRejectV2(t, "refuted_invalid_transition", forgeCertV2(kernel.StatusRefuted,
		makeOb(t, "b1", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "refuted", K: 2, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 2",
			Trace: []kernel.BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "2"}}, // jumped from 0 to 2!
			},
		})))
	mustRejectV2(t, "refuted_bad_init", forgeCertV2(kernel.StatusRefuted,
		makeOb(t, "b2", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "refuted", K: 1, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 2",
			Trace: []kernel.BmcStep{{Step: 0, State: map[string]string{"x": "5"}}},
		})))
	mustRejectV2(t, "refuted_safe_holds", forgeCertV2(kernel.StatusRefuted,
		makeOb(t, "b3", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "refuted", K: 1, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 5",
			Trace: []kernel.BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "1"}},
			},
		})))
	mustRejectV2(t, "refuted_depth_exceeded", forgeCertV2(kernel.StatusRefuted,
		makeOb(t, "b4", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "refuted", K: 0, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 1",
			Trace: []kernel.BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "1"}},
			},
		})))
	// bounded promoted to PROVED & missing sub-proof
	mustRejectV2(t, "bounded_promoted_proved", forgeCertV2(kernel.StatusProved,
		makeOb(t, "b5", kernel.StatusProved, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "bounded", K: 3, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0",
		}, validSmtUnsatContradiction(t, "sp", "UNSAT"))))
	mustRejectV2(t, "bounded_missing_subproof", forgeCertV2(kernel.StatusBounded,
		makeOb(t, "b6", kernel.StatusBounded, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "bounded", K: 3, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0",
		})))
	// k_induction missing sub-proofs
	mustRejectV2(t, "kind_missing_subproofs", forgeCertV2(kernel.StatusProved,
		makeOb(t, "b7", kernel.StatusProved, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0",
		}, validReflOb(t, "base", "base"), validReflOb(t, "step", "step"))))

	// REAL BUG [HIGH]: bounded accepts unrelated SmtUnsat sub-proof for FALSE safety claim!
	probeV2Bug(t, "bounded_unrelated_subproof", "HIGH", "verify_v2.go:3330-3344",
		"BmcCert bounded never binds its SmtUnsat/SatUnsatRup sub-proof to Init/Trans/Safe/K; accepts unrelated (x)&(!x) for FALSE invariant x==0 with x_next=x+1!",
		forgeCertV2(kernel.StatusBounded, makeOb(t, "bu", kernel.StatusBounded, kernel.RuleBmcCert, "x==0 for k<=10 (FALSE!)",
			kernel.BmcCertEvidence{Mode: "bounded", K: 10, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x == 0"},
			validSmtUnsatContradiction(t, "fake-sp", "unrelated"))))

	// REAL BUG [HIGH]: k_induction accepts 3 unrelated Refl(1==1) sub-proofs for FALSE safety claim!
	probeV2Bug(t, "kind_unrelated_subproofs", "HIGH", "verify_v2.go:3345-3364",
		"BmcCert k_induction accepts ANY 3 PROVED sub-proofs with non-empty Goals (e.g. 1==1) without checking relation to Init/Trans/Safe/K!",
		forgeCertV2(kernel.StatusProved, makeOb(t, "ku", kernel.StatusProved, kernel.RuleBmcCert, "x==0 forever (FALSE!)",
			kernel.BmcCertEvidence{Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x == 0"},
			validReflOb(t, "b", "1 == 1"), validReflOb(t, "s", "1 == 1"), validReflOb(t, "p", "1 == 1"))))

	// REAL BUG [MEDIUM]: refuted trace allows injecting x_next in state[0] when state[1] omits x!
	probeV2Bug(t, "refuted_state0_next_injection", "MEDIUM", "verify_v2.go:3310-3324",
		"BmcCert refuted copies state[i] into tenv before state[i+1]'s *_next aliases; omitting x from state[1] lets state[0] forge x_next!",
		forgeCertV2(kernel.StatusRefuted, makeOb(t, "inj", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
			Mode: "refuted", K: 1, Init: "x == 0 && y == 0", Trans: "y_next == x_next", Safe: "y < 10",
			Trace: []kernel.BmcStep{
				{Step: 0, State: map[string]string{"x": "0", "y": "0", "x_next": "100"}},
				{Step: 1, State: map[string]string{"y": "100"}}, // x omitted!
			},
		})))
}

// ============================================================================
// 11. SynthCert
// ============================================================================

func TestRedTeamV2Kernel_SynthCert(t *testing.T) {
	mustRejectV2(t, "bounded_fails_test", forgeCertV2(kernel.StatusBounded,
		makeOb(t, "sy1", kernel.StatusBounded, kernel.RuleSynthCert, "synth", kernel.SynthCertEvidence{
			Spec: "res == 2*x", Candidate: "x + 1", Mode: "bounded",
			Inputs: []map[string]string{{"x": "3"}}, // 4 != 6
		})))
	mustRejectV2(t, "bounded_promoted_proved", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sy2", kernel.StatusProved, kernel.RuleSynthCert, "synth", kernel.SynthCertEvidence{
			Spec: "res == 2*x", Candidate: "x + x", Mode: "bounded",
			Inputs: []map[string]string{{"x": "3"}},
		})))
	mustRejectV2(t, "smt_wrong_rule", forgeCertV2(kernel.StatusProved,
		makeOb(t, "sy3", kernel.StatusProved, kernel.RuleSynthCert, "synth", kernel.SynthCertEvidence{
			Spec: "res == 2*x", Candidate: "x + x", Mode: "smt",
		}, validReflOb(t, "r", "1 == 1"))))
	mustRejectV2(t, "bounded_empty_inputs", forgeCertV2(kernel.StatusBounded,
		makeOb(t, "sy4", kernel.StatusBounded, kernel.RuleSynthCert, "synth", kernel.SynthCertEvidence{
			Spec: "res == 2*x", Candidate: "x + x", Mode: "bounded",
		})))

	// REAL BUG [HIGH]: smt mode accepts ANY unrelated SmtUnsat sub-proof for FALSE candidate!
	probeV2Bug(t, "smt_unrelated_subproof", "HIGH", "verify_v2.go:3383-3397",
		"SynthCert smt never binds its SmtUnsat sub-proof to Spec/Candidate; accepts (x)&(!x) for FALSE candidate 0 vs res==999!",
		forgeCertV2(kernel.StatusProved, makeOb(t, "syu", kernel.StatusProved, kernel.RuleSynthCert, "0 satisfies res==999 (FALSE!)",
			kernel.SynthCertEvidence{Spec: "res == 999", Candidate: "0", Mode: "smt"},
			validSmtUnsatContradiction(t, "fake-smt", "unrelated"))))

	// REAL BUG [MEDIUM]: bounded mode does not overwrite inp["result"] when ResultVar != "result"!
	probeV2Bug(t, "bounded_result_alias_spoof", "MEDIUM", "verify_v2.go:3430-3433",
		"SynthCert bounded skips overwriting env['result'] when input map supplies 'result', letting FALSE candidate 0 satisfy spec 'result == 999'!",
		forgeCertV2(kernel.StatusBounded, makeOb(t, "syr", kernel.StatusBounded, kernel.RuleSynthCert, "0 satisfies result==999",
			kernel.SynthCertEvidence{Spec: "result == 999", Candidate: "0", Mode: "bounded", Inputs: []map[string]string{{"x": "1", "result": "999"}}})))
}

// ============================================================================
// 12. LoopInvariant
// ============================================================================

func TestRedTeamV2Kernel_LoopInvariant(t *testing.T) {
	ev := kernel.LoopInvariantEvidence{Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x >= 0", Post: "x == 10"}
	boundedOb := makeOb(t, "bd", kernel.StatusBounded, kernel.RuleBoundedForall, "bd",
		kernel.BoundedForallEvidence{Var: "x", Lo: "0", Hi: "2", Expr: "x >= 0", Limit: 10})

	// Status promotion: BOUNDED sub-proof cannot claim PROVED!
	mustRejectV2(t, "promote_bounded_to_proved", forgeCertV2(kernel.StatusProved,
		makeOb(t, "li1", kernel.StatusProved, kernel.RuleLoopInvariant, "loop", ev,
			validReflOb(t, "base", "1 == 1"), validReflOb(t, "step", "1 == 1"), boundedOb)))
	// Missing sub-proofs (< 3).
	mustRejectV2(t, "missing_exit_subproof", forgeCertV2(kernel.StatusProved,
		makeOb(t, "li2", kernel.StatusProved, kernel.RuleLoopInvariant, "loop", ev,
			validReflOb(t, "base", "1 == 1"), validReflOb(t, "step", "1 == 1"))))
	// Missing role ID referenced by BaseID.
	evRole := ev
	evRole.BaseID, evRole.StepID, evRole.PostID = "base", "step", "missing"
	mustRejectV2(t, "missing_role_id", forgeCertV2(kernel.StatusProved,
		makeOb(t, "li3", kernel.StatusProved, kernel.RuleLoopInvariant, "loop", evRole,
			validReflOb(t, "base", "1 == 1"), validReflOb(t, "step", "1 == 1"), validReflOb(t, "post", "1 == 1"))))
	// Reused role ID.
	evReuse := ev
	evReuse.BaseID, evReuse.StepID, evReuse.PostID = "base", "base", "post"
	mustRejectV2(t, "reused_role_id", forgeCertV2(kernel.StatusProved,
		makeOb(t, "li4", kernel.StatusProved, kernel.RuleLoopInvariant, "loop", evReuse,
			validReflOb(t, "base", "1 == 1"), validReflOb(t, "step", "1 == 1"), validReflOb(t, "post", "1 == 1"))))

	// REAL BUG [HIGH]: LoopInvariant never binds sub-proofs (or even their Goals!) to Pre/Cond/Trans/Inv/Post!
	probeV2Bug(t, "unrelated_blank_goal_subproofs", "HIGH", "verify_v2.go:3449-3501",
		"LoopInvariant accepts ANY 3 unrelated PROVED sub-proofs (even with blank Goals!) for FALSE invariant x==999!",
		forgeCertV2(kernel.StatusProved, makeOb(t, "liu", kernel.StatusProved, kernel.RuleLoopInvariant, "FALSE invariant x==999",
			kernel.LoopInvariantEvidence{Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x == 999", Post: "x == -1"},
			validSmtUnsatContradiction(t, "b", ""), validSmtUnsatContradiction(t, "s", ""), validSmtUnsatContradiction(t, "p", ""))))
}

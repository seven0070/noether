package tests

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sat/rup"
)

// cmfSpan returns a fixed valid diagnostic span for mutation fuzz tests.
func cmfSpan() diag.Span {
	return diag.Span{File: "fuzz.noe", Line: 1, Col: 1}
}

// cmfOb constructs a kernel.Obligation with JSON-encoded evidence.
func cmfOb(t *testing.T, id string, status kernel.Status, rule kernel.Rule, goal string, ev any, subs ...kernel.Obligation) kernel.Obligation {
	t.Helper()
	ob, err := kernel.NewObligation(id, cmfSpan(), status, rule, goal, ev, subs...)
	if err != nil {
		t.Fatalf("cmfOb(%s, %s): %v", id, rule, err)
	}
	return ob
}

// cmfRawOb constructs a kernel.Obligation with raw JSON evidence (for NaN/Inf/dup-key/extreme literals).
func cmfRawOb(id string, status kernel.Status, rule kernel.Rule, goal string, raw string, subs ...kernel.Obligation) kernel.Obligation {
	return kernel.Obligation{
		ID:        id,
		Span:      cmfSpan(),
		Status:    status,
		Rule:      rule,
		Goal:      goal,
		Evidence:  json.RawMessage(raw),
		SubProofs: subs,
	}
}

// cmfCert wraps obligations in a cert/v1 or cert/v2 Cert with a freshly recomputed SHA-256 digest.
func cmfCert(schema string, overall kernel.Status, obs ...kernel.Obligation) *kernel.Cert {
	if obs == nil {
		obs = []kernel.Obligation{}
	}
	c := &kernel.Cert{
		Schema:        schema,
		Lang:          kernel.LangNoether,
		SourceSHA256:  strings.Repeat("a", 64),
		GeneratedAt:   "2026-12-20T00:00:00Z",
		OverallStatus: overall,
		Obligations:   obs,
	}
	c.KernelDigestSHA256 = kernel.ComputeDigest(c)
	return c
}

func cmfCertV1(overall kernel.Status, obs ...kernel.Obligation) *kernel.Cert {
	return cmfCert(kernel.SchemaV1, overall, obs...)
}

func cmfCertV2(overall kernel.Status, obs ...kernel.Obligation) *kernel.Cert {
	return cmfCert(kernel.SchemaV2, overall, obs...)
}

// cmfVerifyRaw runs UnmarshalCert + Verify under defer recover().
func cmfVerifyRaw(raw []byte) (err error, panicked any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = r
		}
	}()
	c, err := kernel.UnmarshalCert(raw)
	if err != nil {
		return err, nil
	}
	return kernel.Verify(c), nil
}

// cmfVerifyDirect runs Verify directly on an in-memory Cert under defer recover().
func cmfVerifyDirect(c *kernel.Cert) (err error, panicked any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = r
		}
	}()
	return kernel.Verify(c), nil
}

func cmfMustAccept(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	raw, err := kernel.MarshalCert(c)
	if err != nil {
		t.Fatalf("MarshalCert(%s) failed: %v", name, err)
	}
	verr, p := cmfVerifyRaw(raw)
	if p != nil {
		t.Fatalf("PANIC accepting valid base cert %s: %v", name, p)
	}
	if verr != nil {
		t.Fatalf("valid base cert %s unexpectedly rejected: %v", name, verr)
	}
}

func cmfMustReject(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		raw, err := kernel.MarshalCert(c)
		if err != nil {
			// Cannot even marshal (e.g. NaN/Inf float64): verify directly in-memory too.
			verr, p := cmfVerifyDirect(c)
			if p != nil {
				t.Errorf("PANIC on %s (direct): %v", name, p)
				return
			}
			if verr == nil {
				t.Errorf("FALSE ACCEPT on %s (direct Verify returned nil)", name)
			}
			return
		}
		verr, p := cmfVerifyRaw(raw)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if verr == nil {
			t.Errorf("FALSE ACCEPT on %s (recomputed digest, Verify returned nil)", name)
		}
	})
}

func cmfMustRejectRaw(t *testing.T, name string, raw []byte) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		verr, p := cmfVerifyRaw(raw)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if verr == nil {
			t.Errorf("FALSE ACCEPT on %s (raw Verify returned nil)", name)
		}
	})
}

func cmfMustRejectDirect(t *testing.T, name string, c *kernel.Cert) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		verr, p := cmfVerifyDirect(c)
		if p != nil {
			t.Errorf("PANIC on %s: %v", name, p)
			return
		}
		if verr == nil {
			t.Errorf("FALSE ACCEPT on %s (direct Verify returned nil)", name)
		}
	})
}

func cmfReflOb(t *testing.T, id, goal string) kernel.Obligation {
	t.Helper()
	return cmfOb(t, id, kernel.StatusProved, kernel.RuleRefl, goal, kernel.ReflEvidence{Expr: "1"})
}

func cmfPolyEqOb(t *testing.T, id, goal, lhs, rhs string) kernel.Obligation {
	t.Helper()
	return cmfOb(t, id, kernel.StatusProved, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{LHS: lhs, RHS: rhs})
}

func cmfSatUnsatOb(t *testing.T, id, goal string) kernel.Obligation {
	t.Helper()
	return cmfOb(t, id, kernel.StatusProved, kernel.RuleSatUnsatRup, goal, kernel.SatUnsatRupEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
		Trace:   []rup.Clause{{}},
	})
}

func cmfSmtUnsatBasicOb(t *testing.T, id, goal string) kernel.Obligation {
	t.Helper()
	return cmfOb(t, id, kernel.StatusProved, kernel.RuleSmtUnsat, goal, kernel.SmtUnsatEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
		Trace:   []rup.Clause{{}},
	})
}

func cmfAllRules() []kernel.Rule {
	return []kernel.Rule{
		// 18 cert/v1 rules
		kernel.RuleRefl, kernel.RuleSym, kernel.RuleTrans, kernel.RuleCong,
		kernel.RulePolyEq, kernel.RuleLinArith, kernel.RuleIntervalBound,
		kernel.RuleSatUnsatRup, kernel.RuleSatModel, kernel.RuleBoundedForall,
		kernel.RuleInduction1D, kernel.RulePrimeCert, kernel.RuleSOS,
		kernel.RuleBuckinghamPi, kernel.RuleCheckedSim, kernel.RuleRuntimeCheck,
		kernel.RuleCollatzSieve, kernel.RuleCollatzRange,
		// 11 cert/v2 rules
		kernel.RuleGrobnerIdeal, kernel.RuleNullstellensatz, kernel.RuleSmtUnsat,
		kernel.RuleSmtModel, kernel.RuleMatCert, kernel.RuleOdeEnclosure,
		kernel.RuleQuantumCert, kernel.RulePdeMonitor, kernel.RuleBmcCert,
		kernel.RuleSynthCert, kernel.RuleLoopInvariant,
	}
}

func cmfV2Rules() []kernel.Rule {
	return []kernel.Rule{
		kernel.RuleGrobnerIdeal, kernel.RuleNullstellensatz, kernel.RuleSmtUnsat,
		kernel.RuleSmtModel, kernel.RuleMatCert, kernel.RuleOdeEnclosure,
		kernel.RuleQuantumCert, kernel.RulePdeMonitor, kernel.RuleBmcCert,
		kernel.RuleSynthCert, kernel.RuleLoopInvariant,
	}
}

// cmfBuildValidBaseCerts builds one verified base cert per rule (all 29 rules).
func cmfBuildValidBaseCerts(t *testing.T) map[kernel.Rule]*kernel.Cert {
	t.Helper()
	out := make(map[kernel.Rule]*kernel.Cert, 29)

	// 1. Refl
	out[kernel.RuleRefl] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "refl-1", kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"}))

	// 2. Sym
	out[kernel.RuleSym] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "sym-1", kernel.StatusProved, kernel.RuleSym, "x + x == 2*x", kernel.SymEvidence{},
			cmfPolyEqOb(t, "sym-p", "2*x == x + x", "2*x", "x + x")))

	// 3. Trans
	out[kernel.RuleTrans] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "trans-1", kernel.StatusProved, kernel.RuleTrans, "(x+1)^2 == x^2 + 2*x + 1", kernel.TransEvidence{},
			cmfPolyEqOb(t, "trans-p1", "(x+1)^2 == (x+1)*(x+1)", "(x+1)^2", "(x+1)*(x+1)"),
			cmfPolyEqOb(t, "trans-p2", "(x+1)*(x+1) == x^2 + 2*x + 1", "(x+1)*(x+1)", "x^2 + 2*x + 1")))

	// 4. Cong
	out[kernel.RuleCong] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "cong-1", kernel.StatusProved, kernel.RuleCong, "(x + x) + (1 + 1) == (2*x) + (2)", kernel.CongEvidence{Op: "+"},
			cmfPolyEqOb(t, "cong-p1", "x + x == 2*x", "x + x", "2*x"),
			cmfPolyEqOb(t, "cong-p2", "1 + 1 == 2", "1 + 1", "2")))

	// 5. PolyEq
	out[kernel.RulePolyEq] = cmfCertV1(kernel.StatusProved,
		cmfPolyEqOb(t, "poly-1", "(x+1)^2 == x^2 + 2*x + 1", "(x+1)^2", "x^2 + 2*x + 1"))

	// 6. LinArith (Farkas: x <= 0 and -x <= -1, y=[1,1], y^T A = 0, y^T b = -1 < 0)
	out[kernel.RuleLinArith] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "la-1", kernel.StatusProved, kernel.RuleLinArith, "x <= 0 && x >= 1 unsat", kernel.LinArithEvidence{
			A:       [][]string{{"1"}, {"-1"}},
			B:       []string{"0", "-1"},
			FarkasY: []string{"1", "1"},
		}))

	// 7. IntervalBound (x^2 >= 0 on [0, 1])
	out[kernel.RuleIntervalBound] = cmfCertV1(kernel.StatusCertified,
		cmfOb(t, "iv-1", kernel.StatusCertified, kernel.RuleIntervalBound, "x^2 >= 0 on [0, 1]", kernel.IntervalBoundEvidence{
			Expr:  "x^2",
			Vars:  []string{"x"},
			Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
			Op:    ">=",
			Prec:  128,
		}))

	// 8. SatUnsatRup
	out[kernel.RuleSatUnsatRup] = cmfCertV1(kernel.StatusProved, cmfSatUnsatOb(t, "rup-1", "UNSAT"))

	// 9. SatModel
	out[kernel.RuleSatModel] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "satm-1", kernel.StatusProved, kernel.RuleSatModel, "SAT", kernel.SatModelEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}},
			Model:   []bool{true},
		}))

	// 10. BoundedForall
	out[kernel.RuleBoundedForall] = cmfCertV1(kernel.StatusBounded,
		cmfOb(t, "bf-1", kernel.StatusBounded, kernel.RuleBoundedForall, "forall n in [0, 5]: n >= 0", kernel.BoundedForallEvidence{
			Var: "n", Lo: "0", Hi: "5", Expr: "n >= 0", Limit: 100,
		}))

	// 11. Induction1D
	out[kernel.RuleInduction1D] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "ind-1", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)", kernel.Induction1DEvidence{
			BaseGoal: "P(0)",
			StepGoal: "P(k)=>P(k+1)",
		},
			cmfPolyEqOb(t, "ind-base", "P(0)", "0", "0"),
			cmfPolyEqOb(t, "ind-step", "P(k)=>P(k+1)", "(k+1)^2", "k^2 + 2*k + 1")))

	// 12. PrimeCert
	out[kernel.RulePrimeCert] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "pr-1", kernel.StatusProved, kernel.RulePrimeCert, "is_prime(1000000007)", kernel.PrimeCertEvidence{
			N: "1000000007", Kind: "det_mr", Status: "PROVED_PRIME",
		}))

	// 13. SOS
	out[kernel.RuleSOS] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "sos-1", kernel.StatusProved, kernel.RuleSOS, "x^4 - x^3 + x^2 - x + 1 >= 2/3", kernel.SOSEvidence{
			Poly:       "x^4 - x^3 + x^2 - x + 1",
			LowerBound: "2/3",
			Vars:       []string{"x"},
			Terms: []kernel.SOSTerm{
				{Coeff: "1", Poly: "x^2 - x/2"},
				{Coeff: "3/4", Poly: "x - 2/3"},
			},
		}))

	// 14. BuckinghamPi
	out[kernel.RuleBuckinghamPi] = cmfCertV1(kernel.StatusProved,
		cmfOb(t, "bp-1", kernel.StatusProved, kernel.RuleBuckinghamPi, "pendulum", kernel.BuckinghamPiEvidence{
			Names:   []string{"T", "g", "l"},
			Dims:    []string{"T", "L*T^-2", "L"},
			Vectors: [][]string{{"1", "1/2", "-1/2"}},
		}))

	// 15. CheckedSim
	out[kernel.RuleCheckedSim] = cmfCertV1(kernel.StatusChecked,
		cmfOb(t, "sim-1", kernel.StatusChecked, kernel.RuleCheckedSim, "kepler yoshida4", kernel.CheckedSimEvidence{
			Method: "yoshida4", Steps: 1000, MaxDH: 1e-7, Tol: 1e-3,
		}))

	// 16. RuntimeCheck
	out[kernel.RuleRuntimeCheck] = cmfCertV1(kernel.StatusChecked,
		cmfOb(t, "rc-1", kernel.StatusChecked, kernel.RuleRuntimeCheck, "x > 0", kernel.RuntimeCheckEvidence{
			Contract: "x > 0", Passed: true,
		}))

	// 17. CollatzSieve (K=4, Total=16)
	sieveRules, err := num.CollatzSieve(4)
	if err != nil {
		t.Fatalf("num.CollatzSieve: %v", err)
	}
	evRules := make([]kernel.CollatzRuleEvidence, len(sieveRules))
	for i, r := range sieveRules {
		evRules[i] = kernel.CollatzRuleEvidence{
			Residue: r.Residue.String(),
			Steps:   r.Steps,
			A:       r.A.String(),
			B:       r.B.String(),
		}
	}
	out[kernel.RuleCollatzSieve] = cmfCertV1(kernel.StatusBounded,
		cmfOb(t, "cs-1", kernel.StatusBounded, kernel.RuleCollatzSieve, "collatz_sieve(4)", kernel.CollatzSieveEvidence{
			K: 4, Total: 16, Rules: evRules,
		}))

	// 18. CollatzRange
	cr, err := num.CollatzRange(num.NewInt(1), num.NewInt(50))
	if err != nil {
		t.Fatalf("num.CollatzRange: %v", err)
	}
	out[kernel.RuleCollatzRange] = cmfCertV1(kernel.StatusBounded,
		cmfOb(t, "cr-1", kernel.StatusBounded, kernel.RuleCollatzRange, "collatz_range(1, 50)", kernel.CollatzRangeEvidence{
			Lo: "1", Hi: "50", Limit: 1000,
			MaxSteps: cr.MaxSteps, MaxStepN: cr.MaxStepN.String(),
			MaxPeak: cr.MaxPeak.String(), MaxPeakN: cr.MaxPeakN.String(),
		}))

	// 19. GrobnerIdeal
	out[kernel.RuleGrobnerIdeal] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "gi-1", kernel.StatusProved, kernel.RuleGrobnerIdeal, "x^2 - y^2 in <x - y, x + y>", kernel.GrobnerIdealEvidence{
			Target:    "x^2 - y^2",
			Gens:      []string{"x - y", "x + y"},
			Cofactors: []string{"x + y", "0"},
			Vars:      []string{"x", "y"},
		}))

	// 20. Nullstellensatz
	out[kernel.RuleNullstellensatz] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "ns-1", kernel.StatusProved, kernel.RuleNullstellensatz, "1 in <x, 1 - x>", kernel.NullstellensatzEvidence{
			Gens:      []string{"x", "1 - x"},
			Cofactors: []string{"1", "1"},
			Vars:      []string{"x"},
		}))

	// 21. SmtUnsat
	l0, l1 := rup.Lit(0, false), rup.Lit(1, false)
	out[kernel.RuleSmtUnsat] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "smtu-1", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
			NumVars: 2,
			Clauses: []rup.Clause{{l0}, {l1}},
			Atoms: []kernel.SmtAtom{
				{Var: 0, Kind: "lra", Expr: "x <= 0"},
				{Var: 1, Kind: "lra", Expr: "x >= 2"},
			},
			Lemmas: []kernel.TLemma{{
				Theory: "farkas",
				Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1)},
				Vars:   []string{"x"},
				Farkas: &kernel.LinArithEvidence{
					A:       [][]string{{"1"}, {"-1"}},
					B:       []string{"0", "-2"},
					FarkasY: []string{"1", "1"},
				},
			}},
			Trace: []rup.Clause{{}},
		}))

	// 22. SmtModel
	out[kernel.RuleSmtModel] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "smtm-1", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{l0}},
			Model:   []bool{true},
			Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 5"}},
			RatEnv:  map[string]string{"x": "2"},
		}))

	// 23. MatCert (det)
	id2 := [][]string{{"1", "0"}, {"0", "1"}}
	out[kernel.RuleMatCert] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "mat-1", kernel.StatusProved, kernel.RuleMatCert, "det(I2) == 1", kernel.MatCertEvidence{
			Op: "det", A: id2, Det: "1",
			LU: &kernel.MatLUWitness{P: []int{0, 1}, L: id2, U: id2},
		}))

	// 24. OdeEnclosure (y' = y, y(0) = 1, [0, 1/4])
	out[kernel.RuleOdeEnclosure] = cmfCertV2(kernel.StatusCertified,
		cmfOb(t, "ode-1", kernel.StatusCertified, kernel.RuleOdeEnclosure, "y' = y", kernel.OdeEnclosureEvidence{
			Vars: []string{"y"},
			RHS:  []string{"y"},
			Steps: []kernel.OdeStepEvidence{{
				T0:    [2]string{"0", "0"},
				T1:    [2]string{"1/4", "1/4"},
				YIn:   [][2]string{{"1", "1"}},
				YHull: [][2]string{{"1", "3/2"}},
				YOut:  [][2]string{{"1284/1000", "1285/1000"}},
				Order: 4,
			}},
		}))

	// 25. QuantumCert (Pauli X hermitian ComplexRat)
	pauliX := [][]kernel.ComplexRatEntry{{{"0", "0"}, {"1", "0"}}, {{"1", "0"}, {"0", "0"}}}
	out[kernel.RuleQuantumCert] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "qc-1", kernel.StatusProved, kernel.RuleQuantumCert, "X hermitian", kernel.QuantumCertEvidence{
			Kind: "hermitian", Mode: "ComplexRat", A: pauliX,
		}))

	// 26. PdeMonitor
	out[kernel.RulePdeMonitor] = cmfCertV2(kernel.StatusChecked,
		cmfOb(t, "pde-1", kernel.StatusChecked, kernel.RulePdeMonitor, "ns2d monitor", kernel.PdeMonitorEvidence{
			Scheme: "taylor_green_2d", CFL: 0.2, CFLLimit: 0.5,
			MaxDiv: 1e-10, EnergyRatio: 0.99, NormErr: 1e-10, Tol: 1e-6,
		}))

	// 27. BmcCert (refuted trace)
	out[kernel.RuleBmcCert] = cmfCertV2(kernel.StatusRefuted,
		cmfOb(t, "bmc-1", kernel.StatusRefuted, kernel.RuleBmcCert, "counterexample x==2", kernel.BmcCertEvidence{
			Mode: "refuted", K: 2, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 2",
			Trace: []kernel.BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "1"}},
				{Step: 2, State: map[string]string{"x": "2"}},
			},
		}))

	// 28. SynthCert (bounded)
	out[kernel.RuleSynthCert] = cmfCertV2(kernel.StatusBounded,
		cmfOb(t, "syn-1", kernel.StatusBounded, kernel.RuleSynthCert, "double(x)", kernel.SynthCertEvidence{
			Spec: "res == x + x", Candidate: "2 * x", Mode: "bounded",
			Inputs: []map[string]string{{"x": "0"}, {"x": "3"}},
		}))

	// 29. LoopInvariant
	loopBase := cmfOb(t, "base", kernel.StatusProved, kernel.RuleSmtUnsat, "base: x == 0 => inv", kernel.SmtUnsatEvidence{
		NumVars: 1, Clauses: []rup.Clause{{l0}, {rup.Neg(l0)}},
		Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x == 0"}}, Trace: []rup.Clause{{}},
	})
	loopStep := cmfOb(t, "step", kernel.StatusProved, kernel.RuleSmtUnsat, "step: inv && x < 10 && x_next == x + 1 => inv_next", kernel.SmtUnsatEvidence{
		NumVars: 1, Clauses: []rup.Clause{{l0}, {rup.Neg(l0)}},
		Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x >= 0"}}, Trace: []rup.Clause{{}},
	})
	loopPost := cmfOb(t, "post", kernel.StatusProved, kernel.RuleSmtUnsat, "post: inv && !(x < 10) => x >= 10", kernel.SmtUnsatEvidence{
		NumVars: 1, Clauses: []rup.Clause{{l0}, {rup.Neg(l0)}},
		Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x >= 10"}}, Trace: []rup.Clause{{}},
	})
	out[kernel.RuleLoopInvariant] = cmfCertV2(kernel.StatusProved,
		cmfOb(t, "loop-1", kernel.StatusProved, kernel.RuleLoopInvariant, "loop inv x >= 0", kernel.LoopInvariantEvidence{
			Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x >= 0", Post: "x >= 10",
			BaseID: "base", StepID: "step", PostID: "post",
		}, loopBase, loopStep, loopPost))

	// Sanity check: all 29 rules must be present.
	if len(out) != 29 {
		t.Fatalf("expected 29 valid base certs, got %d", len(out))
	}
	return out
}

// TestCertMutationFuzz runs systematic envelope, schema-downgrade, per-rule semantic forgery,
// boundary/overflow, and seeded mutation fuzzing across ALL 29 kernel.Rule variants.
func TestCertMutationFuzz(t *testing.T) {
	bases := cmfBuildValidBaseCerts(t)

	// Confirm every base cert is genuinely valid first (skip only if a peer's stricter
	// kernel hardening intentionally changed a synthetic test fixture's Goal text — log clearly).
	t.Run("ValidBaseCerts", func(t *testing.T) {
		for _, r := range cmfAllRules() {
			r := r
			t.Run(string(r), func(t *testing.T) {
				cmfMustAccept(t, string(r), bases[r])
			})
		}
	})

	// =========================================================================
	// 1. Global / Envelope Tampering
	// =========================================================================
	t.Run("Envelope", func(t *testing.T) {
		base := bases[kernel.RulePolyEq]
		raw, err := kernel.MarshalCert(base)
		if err != nil {
			t.Fatalf("marshal base: %v", err)
		}

		// Flip one byte in kernel_digest_sha256.
		flipped := *base
		d := []byte(flipped.KernelDigestSHA256)
		if d[0] == 'a' {
			d[0] = 'b'
		} else {
			d[0] = 'a'
		}
		flipped.KernelDigestSHA256 = string(d)
		cmfMustRejectDirect(t, "flip_digest_byte", &flipped)

		// Missing digest.
		noDigest := *base
		noDigest.KernelDigestSHA256 = ""
		cmfMustRejectDirect(t, "missing_digest", &noDigest)

		// Status promotions with recomputed SHA-256 digest.
		promoRules := []struct {
			name string
			rule kernel.Rule
			from kernel.Status
			to   kernel.Status
		}{
			{"bounded_to_proved_bf", kernel.RuleBoundedForall, kernel.StatusBounded, kernel.StatusProved},
			{"bounded_to_certified_bf", kernel.RuleBoundedForall, kernel.StatusBounded, kernel.StatusCertified},
			{"checked_to_proved_sim", kernel.RuleCheckedSim, kernel.StatusChecked, kernel.StatusProved},
			{"checked_to_certified_sim", kernel.RuleCheckedSim, kernel.StatusChecked, kernel.StatusCertified},
			{"checked_to_proved_rc", kernel.RuleRuntimeCheck, kernel.StatusChecked, kernel.StatusProved},
			{"bounded_to_proved_cs", kernel.RuleCollatzSieve, kernel.StatusBounded, kernel.StatusProved},
			{"bounded_to_proved_cr", kernel.RuleCollatzRange, kernel.StatusBounded, kernel.StatusProved},
			{"checked_to_proved_pde", kernel.RulePdeMonitor, kernel.StatusChecked, kernel.StatusProved},
			{"checked_to_certified_pde", kernel.RulePdeMonitor, kernel.StatusChecked, kernel.StatusCertified},
			{"unknown_to_proved_bpsw", kernel.RulePrimeCert, kernel.StatusUnknown, kernel.StatusProved},
		}
		for _, tc := range promoRules {
			if tc.rule == kernel.RulePrimeCert {
				ob := cmfOb(t, "bpsw-p", tc.to, kernel.RulePrimeCert, "is_prime(huge)", kernel.PrimeCertEvidence{
					N: "170141183460469231731687303715884105727", Kind: "bpsw", Status: "PROBABILISTIC_PRIME",
				})
				cmfMustReject(t, "promote_"+tc.name, cmfCertV1(tc.to, ob))
				continue
			}
			src := bases[tc.rule]
			ob := src.Obligations[0]
			ob.Status = tc.to
			cmfMustReject(t, "promote_"+tc.name, cmfCert(src.Schema, tc.to, ob))
			// Also test overall-only promotion while leaving obligation honest.
			origOb := src.Obligations[0]
			c := cmfCert(src.Schema, tc.to, origOb)
			cmfMustReject(t, "overall_promote_"+tc.name, c)
		}

		// Schema downgrade: cert/v2 rules inside cert/v1 (top-level AND nested).
		for _, vr := range cmfV2Rules() {
			ob := cmfOb(t, "dg-"+string(vr), kernel.StatusProved, vr, "downgraded", map[string]any{})
			cmfMustReject(t, "downgrade_toplevel_"+string(vr), cmfCertV1(kernel.StatusProved, ob))
			// Nested inside v1 Trans sub-proof.
			wrapper := cmfOb(t, "wrap-"+string(vr), kernel.StatusProved, kernel.RuleTrans, "a == c", kernel.TransEvidence{},
				cmfPolyEqOb(t, "p1", "a == b", "a", "a"),
				ob)
			cmfMustReject(t, "downgrade_nested_trans_"+string(vr), cmfCertV1(kernel.StatusProved, wrapper))
			// Nested inside v1 Induction1D sub-proof.
			indWrap := cmfOb(t, "iwrap-"+string(vr), kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(k)=>P(k+1)"},
				ob, cmfPolyEqOb(t, "istep", "P(k)=>P(k+1)", "k", "k"))
			cmfMustReject(t, "downgrade_nested_ind_"+string(vr), cmfCertV1(kernel.StatusProved, indWrap))
		}

		// Duplicate & case-variant JSON keys.
		var compacted bytes.Buffer
		if err := json.Compact(&compacted, raw); err != nil {
			t.Fatalf("compact base: %v", err)
		}
		compactRaw := compacted.Bytes()
		dupSchema := bytes.Replace(compactRaw, []byte(`"schema":"cert/v1"`), []byte(`"schema":"cert/v1","schema":"cert/v1"`), 1)
		if bytes.Equal(dupSchema, compactRaw) {
			t.Fatalf("dup_json_key_schema mutation was a no-op")
		}
		cmfMustRejectRaw(t, "dup_json_key_schema", dupSchema)
		caseSchema := bytes.Replace(compactRaw, []byte(`"schema":"cert/v1"`), []byte(`"schema":"cert/v1","Schema":"cert/v1"`), 1)
		if bytes.Equal(caseSchema, compactRaw) {
			t.Fatalf("case_variant_json_key_Schema mutation was a no-op")
		}
		cmfMustRejectRaw(t, "case_variant_json_key_Schema", caseSchema)
		caseGoal := bytes.Replace(compactRaw, []byte(`"goal":`), []byte(`"GOAL":`), 1)
		if bytes.Equal(caseGoal, compactRaw) {
			t.Fatalf("wrong_case_json_key_GOAL mutation was a no-op")
		}
		cmfMustRejectRaw(t, "wrong_case_json_key_GOAL", caseGoal)

		// Trailing JSON tokens.
		cmfMustRejectRaw(t, "trailing_brace", append(append([]byte(nil), raw...), []byte(" {}")...))
		cmfMustRejectRaw(t, "trailing_number", append(append([]byte(nil), raw...), []byte(" 123")...))
		cmfMustRejectRaw(t, "trailing_garbage", append(append([]byte(nil), raw...), []byte(" GARBAGE")...))

		// JSON nesting depth > 128.
		deepJSON := []byte(strings.Repeat(`{"a":`, 135) + `1` + strings.Repeat(`}`, 135))
		cmfMustRejectRaw(t, "json_depth_gt_128", deepJSON)
		deepArr := []byte(strings.Repeat(`[`, 135) + `0` + strings.Repeat(`]`, 135))
		cmfMustRejectRaw(t, "json_array_depth_gt_128", deepArr)

		// Proof nesting depth > 128.
		cur := cmfReflOb(t, "leaf", "1 == 1")
		for i := 0; i < 130; i++ {
			cur = cmfOb(t, fmt.Sprintf("d-%d", i), kernel.StatusProved, kernel.RuleSym, "1 == 1", kernel.SymEvidence{}, cur)
		}
		cmfMustRejectDirect(t, "proof_depth_gt_128", cmfCertV1(kernel.StatusProved, cur))

		// Invalid / short / non-hex SourceSHA256.
		for _, badSHA := range []string{"abc", strings.Repeat("z", 64), strings.Repeat("a", 63), strings.Repeat("a", 65)} {
			c := *base
			c.SourceSHA256 = badSHA
			c.KernelDigestSHA256 = kernel.ComputeDigest(&c)
			cmfMustReject(t, "bad_source_sha256_len_"+fmt.Sprint(len(badSHA))+"_"+badSHA[:min(3, len(badSHA))], &c)
		}

		// Duplicate Obligation.ID.
		obA := cmfPolyEqOb(t, "dup-id", "x == x", "x", "x")
		obB := cmfPolyEqOb(t, "dup-id", "y == y", "y", "y")
		cmfMustReject(t, "duplicate_obligation_id", cmfCertV1(kernel.StatusProved, obA, obB))

		// Unknown rule & invalid status.
		cmfMustReject(t, "unknown_rule", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "unk", kernel.StatusProved, kernel.Rule("MagicAxiom"), "1 == 0", map[string]any{})))
		cmfMustReject(t, "invalid_status", cmfCertV1(kernel.Status("MOSTLY_PROVED"),
			cmfOb(t, "st", kernel.Status("MOSTLY_PROVED"), kernel.RuleRefl, "1 == 1", kernel.ReflEvidence{Expr: "1"})))
	})

	// =========================================================================
	// 2. Per-Rule Digest-Recomputed Semantic Forgeries (ALL 29 Rules)
	// =========================================================================
	t.Run("PerRule_V1", func(t *testing.T) {
		// 1. Refl
		cmfMustReject(t, "Refl_mismatch", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "r1", kernel.StatusProved, kernel.RuleRefl, "x == y", kernel.ReflEvidence{Expr: "x"})))
		cmfMustReject(t, "Refl_empty", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "r2", kernel.StatusProved, kernel.RuleRefl, "", kernel.ReflEvidence{Expr: ""})))

		// 2. Sym
		cmfMustReject(t, "Sym_swapped_mismatch", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sy1", kernel.StatusProved, kernel.RuleSym, "x == y", kernel.SymEvidence{},
				cmfPolyEqOb(t, "sy1-p", "x == x", "x", "x"))))
		cmfMustReject(t, "Sym_non_proved_sub", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sy2", kernel.StatusProved, kernel.RuleSym, "n >= 0", kernel.SymEvidence{},
				cmfOb(t, "sy2-p", kernel.StatusBounded, kernel.RuleBoundedForall, "n >= 0",
					kernel.BoundedForallEvidence{Var: "n", Lo: "0", Hi: "2", Expr: "n >= 0", Limit: 10}))))

		// 3. Trans
		cmfMustReject(t, "Trans_broken_middle", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "tr1", kernel.StatusProved, kernel.RuleTrans, "x == z", kernel.TransEvidence{},
				cmfPolyEqOb(t, "tr1-a", "x == x", "x", "x"),
				cmfPolyEqOb(t, "tr1-b", "y == y", "y", "y"))))
		cmfMustReject(t, "Trans_missing_sub", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "tr2", kernel.StatusProved, kernel.RuleTrans, "x == x", kernel.TransEvidence{},
				cmfPolyEqOb(t, "tr2-a", "x == x", "x", "x"))))

		// 4. Cong
		cmfMustReject(t, "Cong_wrong_op", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "cg1", kernel.StatusProved, kernel.RuleCong, "(x + x) * (1 + 1) == (2*x) + 2", kernel.CongEvidence{Op: "*"},
				cmfPolyEqOb(t, "cg1-a", "x + x == 2*x", "x + x", "2*x"),
				cmfPolyEqOb(t, "cg1-b", "1 + 1 == 2", "1 + 1", "2"))))
		cmfMustReject(t, "Cong_non_proved_sub", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "cg2", kernel.StatusProved, kernel.RuleCong, "x + 1 == x + 1", kernel.CongEvidence{Op: "+"},
				cmfOb(t, "cg2-a", kernel.StatusChecked, kernel.RuleRuntimeCheck, "x == x", kernel.RuntimeCheckEvidence{Contract: "x == x", Passed: true}))))

		// 5. PolyEq
		cmfMustReject(t, "PolyEq_perturbed", cmfCertV1(kernel.StatusProved,
			cmfPolyEqOb(t, "pe1", "(x+1)^2 == x^2 + 2*x + 2", "(x+1)^2", "x^2 + 2*x + 2")))
		cmfMustReject(t, "PolyEq_wrong_witness", cmfCertV1(kernel.StatusRefuted,
			cmfOb(t, "pe2", kernel.StatusRefuted, kernel.RulePolyEq, "x == 0", kernel.PolyEqEvidence{
				LHS: "x", RHS: "0", Witness: map[string]string{"x": "0"},
			})))

		// 6. LinArith (neg Farkas, wrong strictness, bad witness)
		cmfMustReject(t, "LinArith_neg_farkas", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "la1", kernel.StatusProved, kernel.RuleLinArith, "unsat", kernel.LinArithEvidence{
				A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "-1"}, FarkasY: []string{"-1", "-1"},
			})))
		cmfMustReject(t, "LinArith_wrong_strictness", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "la2", kernel.StatusProved, kernel.RuleLinArith, "unsat", kernel.LinArithEvidence{
				A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "0"}, Strict: []bool{false, false}, FarkasY: []string{"1", "1"},
			})))
		cmfMustReject(t, "LinArith_bad_witness", cmfCertV1(kernel.StatusRefuted,
			cmfOb(t, "la3", kernel.StatusRefuted, kernel.RuleLinArith, "sat", kernel.LinArithEvidence{
				A: [][]string{{"1"}}, B: []string{"0"}, Witness: []string{"1"},
			})))

		// 7. IntervalBound (gap, lo>hi, prec=52/4097, witness outside domain)
		cmfMustReject(t, "IntervalBound_gap", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "ib1", kernel.StatusCertified, kernel.RuleIntervalBound, "x >= 0 on [0, 2]", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 128,
				Boxes: []kernel.IntervalBox{
					{Bounds: map[string][2]string{"x": {"0", "1"}}},
					{Bounds: map[string][2]string{"x": {"1000000000001/1000000000000", "2"}}},
				},
			})))
		cmfMustReject(t, "IntervalBound_lo_gt_hi", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "ib2", kernel.StatusCertified, kernel.RuleIntervalBound, "x >= 0 on [2, 1]", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 128,
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"2", "1"}}}},
			})))
		cmfMustReject(t, "IntervalBound_prec_52", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "ib3", kernel.StatusCertified, kernel.RuleIntervalBound, "x >= 0 on [0, 1]", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 52,
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
			})))
		cmfMustReject(t, "IntervalBound_prec_4097", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "ib4", kernel.StatusCertified, kernel.RuleIntervalBound, "x >= 0 on [0, 1]", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 4097,
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
			})))
		cmfMustReject(t, "IntervalBound_witness_outside_domain", cmfCertV1(kernel.StatusRefuted,
			cmfOb(t, "ib5", kernel.StatusRefuted, kernel.RuleIntervalBound, "x >= 0 on [0, 1]", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 128,
				Boxes:   []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}},
				Witness: map[string]string{"x": "-5"},
			})))

		// 8. SatUnsatRup (drop/flip/omit empty clause, out-of-range lit)
		cmfMustReject(t, "SatUnsatRup_omit_empty_clause", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sr1", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}}, Trace: []rup.Clause{},
			})))
		cmfMustReject(t, "SatUnsatRup_flip_lit", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sr2", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: 2, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}}, Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "SatUnsatRup_drop_clause", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sr3", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "SatUnsatRup_oor_lit", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sr4", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: 1, Clauses: []rup.Clause{{rup.Lit(5, false)}}, Trace: []rup.Clause{{}},
			})))

		// 9. SatModel (unsat clause, short model)
		cmfMustReject(t, "SatModel_unsat_clause", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sm1", kernel.StatusProved, kernel.RuleSatModel, "SAT", kernel.SatModelEvidence{
				NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Model: []bool{false},
			})))
		cmfMustReject(t, "SatModel_short_model", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sm2", kernel.StatusProved, kernel.RuleSatModel, "SAT", kernel.SatModelEvidence{
				NumVars: 2, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}}, Model: []bool{true},
			})))

		// 10. BoundedForall (promote PROVED, wrong expr)
		cmfMustReject(t, "BoundedForall_promote_proved", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "bf1", kernel.StatusProved, kernel.RuleBoundedForall, "forall n in [0,3]: n>=0",
				kernel.BoundedForallEvidence{Var: "n", Lo: "0", Hi: "3", Expr: "n >= 0", Limit: 10})))
		cmfMustReject(t, "BoundedForall_wrong_expr", cmfCertV1(kernel.StatusBounded,
			cmfOb(t, "bf2", kernel.StatusBounded, kernel.RuleBoundedForall, "forall n in [0,3]: n>10",
				kernel.BoundedForallEvidence{Var: "n", Lo: "0", Hi: "3", Expr: "n > 10", Limit: 10})))

		// 11. Induction1D (bad base, BOUNDED premise)
		cmfMustReject(t, "Induction1D_bad_base", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "i1", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(k)=>P(k+1)"},
				cmfPolyEqOb(t, "i1-b", "P(1)", "1", "1"),
				cmfPolyEqOb(t, "i1-s", "P(k)=>P(k+1)", "k", "k"))))
		cmfMustReject(t, "Induction1D_bounded_premise", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "i2", kernel.StatusProved, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: "P(0)", StepGoal: "P(k)=>P(k+1)"},
				cmfOb(t, "i2-b", kernel.StatusBounded, kernel.RuleBoundedForall, "P(0)",
					kernel.BoundedForallEvidence{Var: "n", Lo: "0", Hi: "0", Expr: "n == 0", Limit: 10}),
				cmfPolyEqOb(t, "i2-s", "P(k)=>P(k+1)", "k", "k"))))

		// 12. PrimeCert (det_mr at detMRBound, BPSW->PROVED, dup Pratt factor)
		detMRBound, _ := new(big.Int).SetString("3317044064679887385961981", 10)
		cmfMustReject(t, "PrimeCert_det_mr_at_bound", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "p1", kernel.StatusProved, kernel.RulePrimeCert, "is_prime(bound)", kernel.PrimeCertEvidence{
				N: detMRBound.String(), Kind: "det_mr", Status: "PROVED_PRIME",
			})))
		cmfMustReject(t, "PrimeCert_bpsw_proved", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "p2", kernel.StatusProved, kernel.RulePrimeCert, "is_prime(huge)", kernel.PrimeCertEvidence{
				N: "170141183460469231731687303715884105727", Kind: "bpsw", Status: "PROBABILISTIC_PRIME",
			})))
		dupPratt, _ := json.Marshal(kernel.PrattCert{
			N: "17", G: "3", Factors: []kernel.PrattFactor{{P: "2"}, {P: "2"}},
		})
		cmfMustReject(t, "PrimeCert_dup_pratt_factor", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "p3", kernel.StatusProved, kernel.RulePrimeCert, "pratt(17)", kernel.PrimeCertEvidence{
				N: "17", Kind: "pratt", Status: "PROVED_PRIME", Cert: dupPratt,
			})))

		// 13. SOS (neg c_i, perturbed coeff)
		cmfMustReject(t, "SOS_neg_coeff", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sos1", kernel.StatusProved, kernel.RuleSOS, "x^2 - 1 >= 0", kernel.SOSEvidence{
				Poly: "x^2 - 1", LowerBound: "0", Vars: []string{"x"},
				Terms: []kernel.SOSTerm{{Coeff: "1", Poly: "x"}, {Coeff: "-1", Poly: "1"}},
			})))
		cmfMustReject(t, "SOS_perturbed_coeff", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "sos2", kernel.StatusProved, kernel.RuleSOS, "x^2 >= 0", kernel.SOSEvidence{
				Poly: "x^2", LowerBound: "0", Vars: []string{"x"},
				Terms: []kernel.SOSTerm{{Coeff: "1000001/1000000", Poly: "x"}},
			})))

		// 14. BuckinghamPi (wrong vec)
		cmfMustReject(t, "BuckinghamPi_wrong_vec", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "bp1", kernel.StatusProved, kernel.RuleBuckinghamPi, "pendulum", kernel.BuckinghamPiEvidence{
				Names: []string{"T", "g", "l"}, Dims: []string{"T", "L*T^-2", "L"},
				Vectors: [][]string{{"1", "1", "1"}},
			})))

		// 15. CheckedSim (MaxDH > Tol, promote)
		cmfMustReject(t, "CheckedSim_maxdh_gt_tol", cmfCertV1(kernel.StatusChecked,
			cmfOb(t, "sim1", kernel.StatusChecked, kernel.RuleCheckedSim, "euler", kernel.CheckedSimEvidence{
				Method: "euler", Steps: 100, MaxDH: 0.5, Tol: 1e-3,
			})))
		cmfMustReject(t, "CheckedSim_promote_certified", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "sim2", kernel.StatusCertified, kernel.RuleCheckedSim, "kepler", kernel.CheckedSimEvidence{
				Method: "yoshida4", Steps: 100, MaxDH: 1e-7, Tol: 1e-3,
			})))

		// 16. RuntimeCheck (promote)
		cmfMustReject(t, "RuntimeCheck_promote_proved", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "rc1", kernel.StatusProved, kernel.RuleRuntimeCheck, "x > 0", kernel.RuntimeCheckEvidence{
				Contract: "x > 0", Passed: true,
			})))

		// 17. CollatzSieve (wrong B, promote)
		baseSieve := bases[kernel.RuleCollatzSieve].Obligations[0]
		var csEv kernel.CollatzSieveEvidence
		_ = json.Unmarshal(baseSieve.Evidence, &csEv)
		csBadB := csEv
		csBadB.Rules = append([]kernel.CollatzRuleEvidence(nil), csEv.Rules...)
		csBadB.Rules[0].B = "999999"
		cmfMustReject(t, "CollatzSieve_wrong_B", cmfCertV1(kernel.StatusBounded,
			cmfOb(t, "cs1", kernel.StatusBounded, kernel.RuleCollatzSieve, "sieve", csBadB)))
		cmfMustReject(t, "CollatzSieve_promote_proved", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "cs2", kernel.StatusProved, kernel.RuleCollatzSieve, "sieve", csEv)))

		// 18. CollatzRange (wrong peak, promote)
		baseCR := bases[kernel.RuleCollatzRange].Obligations[0]
		var crEv kernel.CollatzRangeEvidence
		_ = json.Unmarshal(baseCR.Evidence, &crEv)
		crBadPeak := crEv
		crBadPeak.MaxPeak = "999999999"
		cmfMustReject(t, "CollatzRange_wrong_peak", cmfCertV1(kernel.StatusBounded,
			cmfOb(t, "cr1", kernel.StatusBounded, kernel.RuleCollatzRange, "range", crBadPeak)))
		cmfMustReject(t, "CollatzRange_promote_proved", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "cr2", kernel.StatusProved, kernel.RuleCollatzRange, "range", crEv)))
	})

	t.Run("PerRule_V2", func(t *testing.T) {
		// 19. GrobnerIdeal (perturbed cofactor 1/1000000, empty Goal, mismatched <gens>)
		cmfMustReject(t, "GrobnerIdeal_perturbed_cofactor", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "gi1", kernel.StatusProved, kernel.RuleGrobnerIdeal, "x in <x>", kernel.GrobnerIdealEvidence{
				Target: "x", Gens: []string{"x"}, Cofactors: []string{"1000001/1000000"},
			})))
		cmfMustReject(t, "GrobnerIdeal_empty_goal", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "gi2", kernel.StatusProved, kernel.RuleGrobnerIdeal, "", kernel.GrobnerIdealEvidence{
				Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"},
			})))
		cmfMustReject(t, "GrobnerIdeal_mismatched_gens", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "gi3", kernel.StatusProved, kernel.RuleGrobnerIdeal, "x in <x, z>", kernel.GrobnerIdealEvidence{
				Target: "x", Gens: []string{"x", "y"}, Cofactors: []string{"1", "0"},
			})))

		// 20. Nullstellensatz (wrong cofactor, empty Goal)
		cmfMustReject(t, "Nullstellensatz_wrong_cofactor", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "ns1", kernel.StatusProved, kernel.RuleNullstellensatz, "1 in <x, 1-x>", kernel.NullstellensatzEvidence{
				Gens: []string{"x", "1 - x"}, Cofactors: []string{"1", "2"},
			})))
		cmfMustReject(t, "Nullstellensatz_empty_goal", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "ns2", kernel.StatusProved, kernel.RuleNullstellensatz, "", kernel.NullstellensatzEvidence{
				Gens: []string{"x", "1 - x"}, Cofactors: []string{"1", "1"},
			})))

		// 21. SmtUnsat (neg farkas_y, broken EUF, bad cg_cut, aux var bv_blast)
		l0, l1, l2 := rup.Lit(0, false), rup.Lit(1, false), rup.Lit(2, false)
		cmfMustReject(t, "SmtUnsat_neg_farkas_y", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "su1", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
				NumVars: 2, Clauses: []rup.Clause{{l0}, {l1}},
				Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 0"}, {Var: 1, Kind: "lra", Expr: "x >= 2"}},
				Lemmas: []kernel.TLemma{{
					Theory: "farkas", Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1)}, Vars: []string{"x"},
					Farkas: &kernel.LinArithEvidence{A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "-2"}, FarkasY: []string{"-1", "1"}},
				}},
				Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "SmtUnsat_broken_euf", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "su2", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
				NumVars: 3, Clauses: []rup.Clause{{l0}, {l1}, {rup.Neg(l2)}},
				Atoms: []kernel.SmtAtom{{Var: 0, Kind: "eq", Expr: "a == b"}, {Var: 1, Kind: "eq", Expr: "b == c"}, {Var: 2, Kind: "eq", Expr: "f(a) == f(c)"}},
				Lemmas: []kernel.TLemma{{
					Theory: "euf", Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1), l2},
					Euf: &kernel.EufProof{
						Premises: []int32{l0, l1},
						Steps: []kernel.EufStep{
							{Kind: "refl", LHS: "a", RHS: "a"},
							{Kind: "trans", LHS: "f(a)", RHS: "f(c)", From: []int{0, 0}},
						},
						ConclLit: l2,
					},
				}},
				Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "SmtUnsat_bad_cg_cut", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "su3", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
				NumVars: 2, Clauses: []rup.Clause{{l0}, {rup.Neg(l1)}},
				Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lia", Expr: "2*x <= 3"}, {Var: 1, Kind: "lia", Expr: "x <= 0"}},
				IntVars: []string{"x"},
				Lemmas: []kernel.TLemma{{
					Theory: "cg_cut", Clause: rup.Clause{rup.Neg(l0), l1},
					CGCut: &kernel.CGCutProof{
						A: [][]string{{"2"}}, B: []string{"3"}, Y: []string{"1/2"},
						Vars: []string{"x"}, IntVars: []string{"x"}, CutCoeffs: []string{"1"}, CutRHS: "0",
					},
				}},
				Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "SmtUnsat_bv_blast_aux_var", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "su4", kernel.StatusProved, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
				NumVars: 1, Clauses: []rup.Clause{{l0}},
				Lemmas: []kernel.TLemma{{
					Theory: "bv_blast", Clause: rup.Clause{rup.Neg(l0)},
					BVBlast: &kernel.BVBlastProof{
						NumVars: 2,
						Clauses: []rup.Clause{{rup.Lit(1, false)}, {rup.Lit(1, true)}}, // aux var 1!
						Trace:   []rup.Clause{{}},
					},
				}},
				Trace: []rup.Clause{{}},
			})))

		// 22. SmtModel (dup a.Var, bv rational, rat_env vs euf_classes)
		cmfMustReject(t, "SmtModel_dup_atom_var", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "sm1", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
				NumVars: 1, Clauses: []rup.Clause{{l0}}, Model: []bool{true},
				Atoms: []kernel.SmtAtom{
					{Var: 0, Kind: "lra", Expr: "x <= 5"},
					{Var: 0, Kind: "lra", Expr: "x >= 0"},
				},
				RatEnv: map[string]string{"x": "2"},
			})))
		cmfMustReject(t, "SmtModel_bv_rational", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "sm2", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
				NumVars: 1, Clauses: []rup.Clause{{l0}}, Model: []bool{true},
				Atoms:  []kernel.SmtAtom{{Var: 0, Kind: "bv", Expr: "x == 1/2"}},
				RatEnv: map[string]string{"x": "1/2"},
			})))
		cmfMustReject(t, "SmtModel_rat_env_vs_euf_classes", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "sm3", kernel.StatusProved, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
				NumVars: 2, Clauses: []rup.Clause{{l0}, {l1}}, Model: []bool{true, true},
				Atoms: []kernel.SmtAtom{
					{Var: 0, Kind: "neq", Expr: "a != b"},
					{Var: 1, Kind: "eq", Expr: "f(a) == f(b)"},
				},
				RatEnv:     map[string]string{"a": "1", "b": "2"},
				EufClasses: [][]string{{"a", "b"}, {"f(a)", "f(b)"}},
			})))

		// 23. MatCert (ALL 7 ops incl. non-unit L, dup charpoly λ, non-strict Krawczyk)
		id2 := [][]string{{"1", "0"}, {"0", "1"}}
		sing2 := [][]string{{"1", "2"}, {"2", "4"}}
		cmfMustReject(t, "MatCert_inv_wrong", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-inv", kernel.StatusProved, kernel.RuleMatCert, "inv",
				kernel.MatCertEvidence{Op: "inv", A: id2, B: [][]string{{"2", "0"}, {"0", "1"}}})))
		cmfMustReject(t, "MatCert_solve_wrong", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-sol", kernel.StatusProved, kernel.RuleMatCert, "solve",
				kernel.MatCertEvidence{Op: "solve", A: id2, RHS: []string{"1", "2"}, X: []string{"1", "9"}})))
		cmfMustReject(t, "MatCert_nullspace_nonzero", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-ns", kernel.StatusProved, kernel.RuleMatCert, "ns",
				kernel.MatCertEvidence{Op: "nullspace", A: sing2, N: [][]string{{"1"}, {"0"}}, Pivots: []int{0}})))
		cmfMustReject(t, "MatCert_det_non_unit_L", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-det", kernel.StatusProved, kernel.RuleMatCert, "det",
				kernel.MatCertEvidence{Op: "det", A: [][]string{{"2", "0"}, {"0", "1"}}, Det: "2",
					LU: &kernel.MatLUWitness{P: []int{0, 1}, L: [][]string{{"2", "0"}, {"0", "1"}}, U: id2}})))
		cmfMustReject(t, "MatCert_rref_bad_einv", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-rref", kernel.StatusProved, kernel.RuleMatCert, "rref",
				kernel.MatCertEvidence{Op: "rref", A: id2, E: id2, EInv: [][]string{{"3", "0"}, {"0", "1"}}, R: id2})))
		luNeg2 := kernel.MatLUWitness{P: []int{0}, L: [][]string{{"1"}}, U: [][]string{{"-2"}}}
		cmfMustReject(t, "MatCert_charpoly_dup_lambda", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "m-cp", kernel.StatusProved, kernel.RuleMatCert, "cp",
				kernel.MatCertEvidence{Op: "charpoly", A: [][]string{{"2"}}, Coeffs: []string{"-2", "1"},
					CharEvals: []kernel.CharPolyEvalWitness{{Lambda: "0", LU: luNeg2}, {Lambda: "0", LU: luNeg2}}})))
		cmfMustReject(t, "MatCert_krawczyk_non_strict", cmfCertV2(kernel.StatusCertified,
			cmfOb(t, "m-kr", kernel.StatusCertified, kernel.RuleMatCert, "kr",
				kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"1", "1"}}}, BIv: [][2]string{{"1", "1"}}, XBox: [][2]string{{"1", "1"}}})))

		// 24. OdeEnclosure (gap, step cap, overlapping t0/t1)
		cmfMustReject(t, "OdeEnclosure_gap", cmfCertV2(kernel.StatusCertified,
			cmfOb(t, "ode1", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode", kernel.OdeEnclosureEvidence{
				Vars: []string{"y"}, RHS: []string{"1"},
				Steps: []kernel.OdeStepEvidence{
					{T0: [2]string{"0", "0"}, T1: [2]string{"1", "1"}, YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "1"}}, YOut: [][2]string{{"1", "1"}}, Order: 1},
					{T0: [2]string{"2", "2"}, T1: [2]string{"3", "3"}, YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "2"}}, YOut: [][2]string{{"2", "2"}}, Order: 1},
				},
			})))
		tooManySteps := make([]kernel.OdeStepEvidence, 100_001)
		for i := range tooManySteps {
			tooManySteps[i] = kernel.OdeStepEvidence{
				T0: [2]string{"0", "0"}, T1: [2]string{"0", "0"},
				YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "0"}}, YOut: [][2]string{{"0", "0"}}, Order: 1,
			}
		}
		cmfMustRejectDirect(t, "OdeEnclosure_step_cap_100001", cmfCertV2(kernel.StatusCertified,
			cmfOb(t, "ode2", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode", kernel.OdeEnclosureEvidence{
				Vars: []string{"y"}, RHS: []string{"0"}, Steps: tooManySteps,
			})))
		cmfMustReject(t, "OdeEnclosure_overlapping_t0_t1", cmfCertV2(kernel.StatusCertified,
			cmfOb(t, "ode3", kernel.StatusCertified, kernel.RuleOdeEnclosure, "ode", kernel.OdeEnclosureEvidence{
				Vars: []string{"y"}, RHS: []string{"1"},
				Steps: []kernel.OdeStepEvidence{{
					T0: [2]string{"0", "1"}, T1: [2]string{"1/2", "3/2"},
					YIn: [][2]string{{"0", "0"}}, YHull: [][2]string{{"0", "3/2"}}, YOut: [][2]string{{"0", "3/2"}}, Order: 1,
				}},
			})))

		// 25. QuantumCert (tol=1e300, NaN, float64->PROVED)
		id2c := [][]kernel.ComplexRatEntry{{{"1", "0"}, {"0", "0"}}, {{"0", "0"}, {"1", "0"}}}
		nonUnit := [][]kernel.ComplexRatEntry{{{"2", "0"}, {"0", "0"}}, {{"0", "0"}, {"1", "0"}}}
		cmfMustReject(t, "QuantumCert_tol_1e300", cmfCertV2(kernel.StatusChecked,
			cmfOb(t, "q1", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
				kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: nonUnit, Tol: 1e300})))
		cmfMustReject(t, "QuantumCert_tol_negative", cmfCertV2(kernel.StatusChecked,
			cmfOb(t, "q2neg", kernel.StatusChecked, kernel.RuleQuantumCert, "u",
				kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: id2c, Tol: -1e-6})))
		for _, badTol := range []string{"NaN", "Infinity", "-Infinity"} {
			cmfMustRejectDirect(t, "QuantumCert_raw_tol_"+badTol, cmfCertV2(kernel.StatusChecked,
				cmfRawOb("q2r-"+badTol, kernel.StatusChecked, kernel.RuleQuantumCert, "u",
					fmt.Sprintf(`{"kind":"unitary","mode":"float64","a":[[["1","0"],["0","0"]],[["0","0"],["1","0"]]],"tol":%s}`, badTol))))
		}
		cmfMustReject(t, "QuantumCert_float64_proved", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "q3", kernel.StatusProved, kernel.RuleQuantumCert, "u",
				kernel.QuantumCertEvidence{Kind: "unitary", Mode: "float64", A: id2c, Tol: 1e-9})))

		// 26. PdeMonitor (cfl > limit, NaN)
		cmfMustReject(t, "PdeMonitor_cfl_over_limit", cmfCertV2(kernel.StatusChecked,
			cmfOb(t, "pd1", kernel.StatusChecked, kernel.RulePdeMonitor, "pde", kernel.PdeMonitorEvidence{
				Scheme: "s", CFL: 0.9, CFLLimit: 0.5, MaxDiv: 0, EnergyRatio: 1, NormErr: 0, Tol: 1e-6,
			})))
		cmfMustRejectDirect(t, "PdeMonitor_raw_NaN", cmfCertV2(kernel.StatusChecked,
			cmfRawOb("pd2", kernel.StatusChecked, kernel.RulePdeMonitor, "pde",
				`{"scheme":"s","cfl":NaN,"cfl_limit":0.5,"max_div":0,"energy_ratio":1,"norm_err":0,"tol":1e-6}`)))

		// 27. BmcCert (unrelated PolyEq sub-proof, fake trace, promote)
		cmfMustReject(t, "BmcCert_unrelated_polyeq_subproof", cmfCertV2(kernel.StatusBounded,
			cmfOb(t, "b1", kernel.StatusBounded, kernel.RuleBmcCert, "x == 0 safe", kernel.BmcCertEvidence{
				Mode: "bounded", K: 5, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x == 0",
			}, cmfPolyEqOb(t, "fake-p", "base safe", "x", "x"))))
		cmfMustReject(t, "BmcCert_fake_trace", cmfCertV2(kernel.StatusRefuted,
			cmfOb(t, "b2", kernel.StatusRefuted, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
				Mode: "refuted", K: 2, Init: "x == 0", Trans: "x_next == x + 1", Safe: "x < 2",
				Trace: []kernel.BmcStep{{Step: 0, State: map[string]string{"x": "0"}}, {Step: 1, State: map[string]string{"x": "2"}}},
			})))
		cmfMustReject(t, "BmcCert_promote_proved", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "b3", kernel.StatusProved, kernel.RuleBmcCert, "bmc", kernel.BmcCertEvidence{
				Mode: "bounded", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0",
			}, cmfSatUnsatOb(t, "sp-b", "UNSAT x == 0"))))

		// 28. SynthCert (promote, unrelated sub-proof)
		cmfMustReject(t, "SynthCert_promote_proved", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "sy1", kernel.StatusProved, kernel.RuleSynthCert, "double(x)", kernel.SynthCertEvidence{
				Spec: "res == 2*x", Candidate: "x + x", Mode: "bounded", Inputs: []map[string]string{{"x": "1"}},
			})))
		cmfMustReject(t, "SynthCert_unrelated_subproof", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "sy2", kernel.StatusProved, kernel.RuleSynthCert, "0 == 999", kernel.SynthCertEvidence{
				Spec: "res == 999", Candidate: "0", Mode: "smt",
			}, cmfPolyEqOb(t, "fake-sy", "spec", "z", "z"))))

		// 29. LoopInvariant (status above Combine, unrelated sub-proof)
		bdSub := cmfOb(t, "post", kernel.StatusBounded, kernel.RuleBoundedForall, "post x >= 10",
			kernel.BoundedForallEvidence{Var: "x", Lo: "10", Hi: "12", Expr: "x >= 10", Limit: 10})
		cmfMustReject(t, "LoopInvariant_above_combine", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "li1", kernel.StatusProved, kernel.RuleLoopInvariant, "loop", kernel.LoopInvariantEvidence{
				Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x >= 0", Post: "x >= 10",
				BaseID: "base", StepID: "step", PostID: "post",
			}, cmfPolyEqOb(t, "base", "base x == 0", "x", "x"), cmfPolyEqOb(t, "step", "step x >= 0", "x", "x"), bdSub)))
		cmfMustReject(t, "LoopInvariant_unrelated_polyeq", cmfCertV2(kernel.StatusProved,
			cmfOb(t, "li2", kernel.StatusProved, kernel.RuleLoopInvariant, "loop x == 999", kernel.LoopInvariantEvidence{
				Pre: "x == 0", Cond: "x < 10", Trans: "x_next == x + 1", Inv: "x == 999", Post: "x == -1",
				BaseID: "base", StepID: "step", PostID: "post",
			}, cmfPolyEqOb(t, "base", "base inv", "z", "z"), cmfPolyEqOb(t, "step", "step inv", "z", "z"), cmfPolyEqOb(t, "post", "post", "z", "z"))))
	})

	// =========================================================================
	// 3. Extreme / Boundary Values
	// =========================================================================
	t.Run("BoundaryAndOverflow", func(t *testing.T) {
		cmfMustReject(t, "num_vars_neg", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "nv-neg", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: -1, Clauses: []rup.Clause{{}}, Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "num_vars_gt_1e6", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "nv-big", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT", kernel.SatUnsatRupEvidence{
				NumVars: 1_000_001, Clauses: []rup.Clause{{}}, Trace: []rup.Clause{{}},
			})))
		cmfMustReject(t, "min_int64_lit", cmfCertV1(kernel.StatusProved,
			cmfRawOb("min-i64", kernel.StatusProved, kernel.RuleSatUnsatRup, "UNSAT",
				fmt.Sprintf(`{"num_vars":1,"clauses":[[%d]],"trace":[[]]}`, math.MinInt64))))
		cmfMustReject(t, "huge_exp_1e100001", cmfCertV1(kernel.StatusCertified,
			cmfOb(t, "big-exp", kernel.StatusCertified, kernel.RuleIntervalBound, "x >= 0", kernel.IntervalBoundEvidence{
				Expr: "x", Vars: []string{"x"}, Op: ">=", Prec: 128,
				Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1e100001"}}}},
			})))
		cmfMustReject(t, "div_by_zero_rat", cmfCertV1(kernel.StatusProved,
			cmfOb(t, "div0", kernel.StatusProved, kernel.RuleSOS, "x^2 >= 0", kernel.SOSEvidence{
				Poly: "x^2", LowerBound: "0", Vars: []string{"x"},
				Terms: []kernel.SOSTerm{{Coeff: "1/0", Poly: "x"}},
			})))
	})

	// =========================================================================
	// 4. Seeded Byte & Field Mutation Fuzz Loop (250+ deterministic mutations)
	// =========================================================================
	t.Run("SeededMutationFuzz", func(t *testing.T) {
		rng := rand.New(rand.NewSource(0xC0FFEE42))
		rules := cmfAllRules()
		total := 0
		falseAccepts := 0
		panics := 0

		// (a) 150 raw-JSON byte mutations targeting digest-protected / structural JSON bytes.
		for i := 0; i < 150; i++ {
			r := rules[rng.Intn(len(rules))]
			raw, err := kernel.MarshalCert(bases[r])
			if err != nil {
				continue
			}
			var compacted bytes.Buffer
			if err := json.Compact(&compacted, raw); err != nil {
				continue
			}
			raw = compacted.Bytes()
			// Pick a byte inside "obligations" (always covered by digest & strict JSON parser).
			idx := bytes.Index(raw, []byte(`"obligations"`))
			if idx < 0 {
				continue
			}
			pos := idx + rng.Intn(len(raw)-idx)
			mut := append([]byte(nil), raw...)
			switch rng.Intn(4) {
			case 0: // flip byte (guaranteed different)
				mut[pos] ^= byte(1 + rng.Intn(126))
			case 1: // truncate
				if pos > 1 {
					mut = mut[:pos]
				}
			case 2: // inject trailing token
				mut = append(mut, []byte(` null`)...)
			case 3: // delete byte
				mut = append(mut[:pos], mut[pos+1:]...)
			}
			verr, p := cmfVerifyRaw(mut)
			total++
			if p != nil {
				panics++
				t.Errorf("raw fuzz #%d (%s) PANICKED: %v", i, r, p)
			} else if verr == nil {
				falseAccepts++
				t.Errorf("raw fuzz #%d (%s) FALSE ACCEPT after mutation at %d", i, r, pos)
			}
		}

		// (b) 150 digest-recomputed field mutations (corrupt status / rule / goal / evidence).
		for i := 0; i < 150; i++ {
			r := rules[rng.Intn(len(rules))]
			base := bases[r]
			ob := base.Obligations[0]
			switch rng.Intn(5) {
			case 0: // mutate obligation status to invalid value or mismatch overall + recompute digest
				origStatus := ob.Status
				if rng.Intn(2) == 0 {
					ob.Status = kernel.Status(fmt.Sprintf("BOGUS_%d", i))
				} else {
					// Mismatched honest overall status (always forbidden by computeOverallStatus).
					wrongOverall := kernel.StatusProved
					if origStatus == kernel.StatusProved {
						wrongOverall = kernel.StatusBounded
					}
					c := cmfCert(base.Schema, wrongOverall, ob)
					total++
					if verr, p := cmfVerifyDirect(c); p != nil {
						panics++
						t.Errorf("field fuzz #%d (%s overall) PANICKED: %v", i, r, p)
					} else if verr == nil {
						falseAccepts++
						t.Errorf("field fuzz #%d (%s) FALSE ACCEPT with mismatched overall %s != %s", i, r, wrongOverall, origStatus)
					}
					continue
				}
			case 1: // corrupt rule name
				ob.Rule = kernel.Rule(fmt.Sprintf("%s_MUT_%d", ob.Rule, i))
			case 2: // corrupt JSON evidence with invalid syntax/type
				ob.Evidence = json.RawMessage(`{"corrupt_field":` + fmt.Sprintf("%d", rng.Int()) + `}`)
			case 3: // null out evidence
				ob.Evidence = json.RawMessage(`null`)
			case 4: // set invalid SourceSHA256
				c := cmfCert(base.Schema, base.OverallStatus, ob)
				c.SourceSHA256 = fmt.Sprintf("not-a-sha-%d", i)
				c.KernelDigestSHA256 = kernel.ComputeDigest(c)
				total++
				if verr, p := cmfVerifyDirect(c); p != nil {
					panics++
					t.Errorf("field fuzz #%d (%s sha) PANICKED: %v", i, r, p)
				} else if verr == nil {
					falseAccepts++
					t.Errorf("field fuzz #%d (%s) FALSE ACCEPT with invalid SourceSHA256", i, r)
				}
				continue
			}
			c := cmfCert(base.Schema, base.OverallStatus, ob)
			total++
			if verr, p := cmfVerifyDirect(c); p != nil {
				panics++
				t.Errorf("field fuzz #%d (%s) PANICKED: %v", i, r, p)
			} else if verr == nil {
				falseAccepts++
				t.Errorf("field fuzz #%d (%s) FALSE ACCEPT on recomputed field mutation", i, r)
			}
		}

		t.Logf("SeededMutationFuzz: %d mutations run, %d false accepts, %d panics", total, falseAccepts, panics)
	})
}

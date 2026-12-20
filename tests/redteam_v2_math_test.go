package tests

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"noether/internal/kernel"
	"noether/internal/linalg"
	"noether/internal/num"
	"noether/internal/sat/rup"
	"noether/internal/smt"
	"noether/internal/sym"
)

func rat(numVal, denVal int64) *big.Rat {
	return big.NewRat(numVal, denVal)
}

func lin(pairs ...any) smt.LinearExpr {
	e := make(smt.LinearExpr, len(pairs)/2)
	for i := 0; i < len(pairs); i += 2 {
		name := pairs[i].(string)
		switch v := pairs[i+1].(type) {
		case int:
			e[name] = big.NewRat(int64(v), 1)
		case int64:
			e[name] = big.NewRat(v, 1)
		case *big.Rat:
			e[name] = new(big.Rat).Set(v)
		default:
			panic(fmt.Sprintf("unsupported coeff type %T", v))
		}
	}
	return e
}

func lc(e smt.LinearExpr, op smt.CmpOp, rhs *big.Rat) smt.LinearConstraint {
	return smt.LinearConstraint{Coeffs: e, Op: op, RHS: rhs}
}

func hilbertRatMatrix(t *testing.T, n int) *linalg.RatMatrix {
	t.Helper()
	vals := make([]*num.Rat, n*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			vals[i*n+j] = num.NewRat(1, int64(i+j+1))
		}
	}
	m, err := linalg.NewRatMatrix(n, n, vals)
	if err != nil {
		t.Fatalf("NewRatMatrix(H_%d): %v", n, err)
	}
	return m
}

func hilbertIVMatrix(t *testing.T, n int, prec uint) *linalg.IVMatrix {
	t.Helper()
	m := hilbertRatMatrix(t, n)
	ivm, err := linalg.NewIVMatrixFromRat(m, prec)
	if err != nil {
		t.Fatalf("NewIVMatrixFromRat(H_%d): %v", n, err)
	}
	return ivm
}

func evalBVExpr(e smt.BVExpr, env map[string]uint64) uint64 {
	w := e.BVWidth()
	mask := uint64(^uint64(0))
	if w < 64 {
		mask = (uint64(1) << uint(w)) - 1
	}
	switch n := e.(type) {
	case smt.BVVar:
		return env[n.Name] & mask
	case smt.BVConst:
		return n.Val & mask
	case smt.BVNot:
		return (^evalBVExpr(n.X, env)) & mask
	case smt.BVNeg:
		return (0 - evalBVExpr(n.X, env)) & mask
	case smt.BVAdd:
		return (evalBVExpr(n.L, env) + evalBVExpr(n.R, env)) & mask
	case smt.BVSub:
		return (evalBVExpr(n.L, env) - evalBVExpr(n.R, env)) & mask
	case smt.BVAnd:
		return (evalBVExpr(n.L, env) & evalBVExpr(n.R, env)) & mask
	case smt.BVOr:
		return (evalBVExpr(n.L, env) | evalBVExpr(n.R, env)) & mask
	case smt.BVXor:
		return (evalBVExpr(n.L, env) ^ evalBVExpr(n.R, env)) & mask
	case smt.BVShlConst:
		if n.Shift < 0 || n.Shift >= w {
			return 0
		}
		return (evalBVExpr(n.X, env) << uint(n.Shift)) & mask
	case smt.BVLShrConst:
		if n.Shift < 0 || n.Shift >= w {
			return 0
		}
		return (evalBVExpr(n.X, env) >> uint(n.Shift)) & mask
	default:
		panic(fmt.Sprintf("unknown BVExpr %T", e))
	}
}

func evalBVPred(p smt.BVPred, env map[string]uint64) bool {
	w := p.L.BVWidth()
	l := evalBVExpr(p.L, env)
	r := evalBVExpr(p.R, env)
	switch p.Kind {
	case "eq":
		return l == r
	case "neq":
		return l != r
	case "ult":
		return l < r
	case "ule":
		return l <= r
	case "slt":
		signBit := uint64(1) << uint(w-1)
		sl := int64(l)
		if l&signBit != 0 {
			sl -= int64(uint64(1) << uint(w))
		}
		sr := int64(r)
		if r&signBit != 0 {
			sr -= int64(uint64(1) << uint(w))
		}
		return sl < sr
	default:
		panic(fmt.Sprintf("unknown BVPred %q", p.Kind))
	}
}

func formatRatLinConstraint(c smt.LinearConstraint) string {
	var parts []string
	for k, v := range c.Coeffs {
		parts = append(parts, fmt.Sprintf("(%s)*%s", v.RatString(), k))
	}
	if len(parts) == 0 {
		parts = []string{"0"}
	}
	return fmt.Sprintf("%s %s %s", strings.Join(parts, " + "), c.Op.String(), c.RHS.RatString())
}

func verifyLRAKernelCert(t *testing.T, s *smt.Solver, res smt.Result, atoms []kernel.SmtAtom) {
	t.Helper()
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("RUP verification failed: %v", err)
	}
	var kLemmas []kernel.TLemma
	for i, lem := range res.Lemmas {
		if lem.Kind != "farkas" || lem.Farkas == nil {
			continue
		}
		vset := map[string]bool{}
		for _, r := range lem.Farkas.Rows {
			for k := range r.Coeffs {
				vset[k] = true
			}
		}
		var vars []string
		for k := range vset {
			vars = append(vars, k)
		}
		A := make([][]string, len(lem.Farkas.Rows))
		B := make([]string, len(lem.Farkas.Rows))
		strict := make([]bool, len(lem.Farkas.Rows))
		Y := make([]string, len(lem.Farkas.Rows))
		rowLits := make([]int32, len(lem.Farkas.Rows))
		for ri, r := range lem.Farkas.Rows {
			ar := make([]string, len(vars))
			for j, v := range vars {
				if cs, ok := r.Coeffs[v]; ok {
					ar[j] = cs
				} else {
					ar[j] = "0"
				}
			}
			A[ri] = ar
			B[ri] = r.RHS
			strict[ri] = r.Strict
			Y[ri] = r.Weight
			rowLits[ri] = r.Lit ^ 1
		}
		kLemmas = append(kLemmas, kernel.TLemma{
			Theory:  "farkas",
			Clause:  lem.Clause,
			Vars:    vars,
			RowLits: rowLits,
			Farkas: &kernel.LinArithEvidence{
				A:       A,
				B:       B,
				Strict:  strict,
				FarkasY: Y,
			},
		})
		_ = i
	}
	ev := kernel.SmtUnsatEvidence{
		NumVars: res.NumVars,
		Clauses: res.OrigCNF,
		Atoms:   atoms,
		Lemmas:  kLemmas,
		Trace:   res.RUPTrace,
	}
	obl, err := kernel.NewObligation("rt_lra_unsat", kernel.Obligation{}.Span, kernel.StatusRefuted, kernel.RuleSmtUnsat, "UNSAT", ev)
	if err != nil {
		t.Fatalf("NewObligation: %v", err)
	}
	if err := kernel.VerifyObligation(&obl); err != nil {
		t.Fatalf("kernel.VerifyObligation(RuleSmtUnsat/farkas) failed: %v", err)
	}
}

func TestRedTeamV2Math(t *testing.T) {
	t.Run("LRA", func(t *testing.T) {
		cases := []struct {
			name        string
			constraints []smt.LinearConstraint
			want        smt.Status
			checkKernel bool
		}{
			{"strict_lt_ge_0", []smt.LinearConstraint{lc(lin("x", 1), smt.OpLT, rat(0, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1))}, smt.UNSAT, true},
			{"strict_le_gt_0", []smt.LinearConstraint{lc(lin("x", 1), smt.OpLE, rat(0, 1)), lc(lin("x", 1), smt.OpGT, rat(0, 1))}, smt.UNSAT, true},
			{"strict_lt_gt_0", []smt.LinearConstraint{lc(lin("x", 1), smt.OpLT, rat(0, 1)), lc(lin("x", 1), smt.OpGT, rat(0, 1))}, smt.UNSAT, true},
			{"nonstrict_le_ge_0", []smt.LinearConstraint{lc(lin("x", 1), smt.OpLE, rat(0, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1))}, smt.SAT, false},
			{"tiny_open_interval", []smt.LinearConstraint{lc(lin("x", 1), smt.OpGT, rat(0, 1)), lc(lin("x", 1), smt.OpLT, new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil)))}, smt.SAT, false},
			{"sum_strict_unsat", []smt.LinearConstraint{lc(lin("x", 1, "y", 1), smt.OpLT, rat(1, 1)), lc(lin("x", 1), smt.OpGE, rat(1, 2)), lc(lin("y", 1), smt.OpGE, rat(1, 2))}, smt.UNSAT, true},
			{"sum_nonstrict_sat", []smt.LinearConstraint{lc(lin("x", 1, "y", 1), smt.OpLE, rat(1, 1)), lc(lin("x", 1), smt.OpGE, rat(1, 2)), lc(lin("y", 1), smt.OpGE, rat(1, 2))}, smt.SAT, false},
			{"rational_sat", []smt.LinearConstraint{lc(lin("x", rat(1, 3)), smt.OpLE, rat(1, 2)), lc(lin("x", 1), smt.OpGE, rat(3, 2))}, smt.SAT, false},
			{"rational_strict_unsat", []smt.LinearConstraint{lc(lin("x", rat(1, 3)), smt.OpLT, rat(1, 2)), lc(lin("x", 1), smt.OpGE, rat(3, 2))}, smt.UNSAT, true},
			{"rational_2var_unsat", []smt.LinearConstraint{lc(lin("x", rat(1, 3), "y", rat(1, 7)), smt.OpLE, rat(1, 11)), lc(lin("x", 7, "y", 3), smt.OpGT, rat(21, 11))}, smt.UNSAT, true},
			{"unbounded_sat", []smt.LinearConstraint{lc(lin("x", 1), smt.OpGE, rat(100, 1))}, smt.SAT, false},
			{"empty_sat", nil, smt.SAT, false},
			{"const_false_le", []smt.LinearConstraint{lc(lin(), smt.OpLE, rat(-1, 1))}, smt.UNSAT, true},
			{"const_false_lt_zero", []smt.LinearConstraint{lc(lin(), smt.OpLT, rat(0, 1))}, smt.UNSAT, true},
			{"const_true_le_zero", []smt.LinearConstraint{lc(lin(), smt.OpLE, rat(0, 1))}, smt.SAT, false},
			{"eq_contradiction", []smt.LinearConstraint{lc(lin("x", 1), smt.OpEQ, rat(1, 3)), lc(lin("x", 3), smt.OpLT, rat(1, 1))}, smt.UNSAT, true},
			{"degenerate_vertex", []smt.LinearConstraint{lc(lin("x", 1, "y", 1), smt.OpLE, rat(1, 1)), lc(lin("x", 1, "y", -1), smt.OpLE, rat(1, 1)), lc(lin("x", -1), smt.OpLE, rat(-1, 1)), lc(lin("y", 1), smt.OpLE, rat(0, 1)), lc(lin("y", -1), smt.OpLE, rat(0, 1))}, smt.SAT, false},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				s := smt.NewSolver()
				var atoms []kernel.SmtAtom
				for _, c := range tc.constraints {
					if c.Op == smt.OpEQ {
						c1 := lc(c.Coeffs, smt.OpLE, c.RHS)
						c2 := lc(c.Coeffs, smt.OpGE, c.RHS)
						l1 := s.Arith(c1)
						l2 := s.Arith(c2)
						s.AddClause(l1)
						s.AddClause(l2)
						atoms = append(atoms,
							kernel.SmtAtom{Var: rup.LitVar(l1), Kind: "lra", Expr: formatRatLinConstraint(c1)},
							kernel.SmtAtom{Var: rup.LitVar(l2), Kind: "lra", Expr: formatRatLinConstraint(c2)},
						)
						continue
					}
					l := s.Arith(c)
					s.AddClause(l)
					atoms = append(atoms, kernel.SmtAtom{Var: rup.LitVar(l), Kind: "lra", Expr: formatRatLinConstraint(c)})
				}
				res := s.Solve(true)
				if res.Status != tc.want {
					t.Fatalf("%s: got %s, want %s", tc.name, res.Status, tc.want)
				}
				if res.Status == smt.SAT {
					for _, c := range tc.constraints {
						if !c.Eval(res.RatEnv) {
							t.Fatalf("%s: SAT model %v violates constraint %v", tc.name, res.RatEnv, c)
						}
					}
				} else if res.Status == smt.UNSAT {
					for _, lem := range res.Lemmas {
						if lem.Kind == "farkas" {
							if err := smt.VerifyFarkas(lem.Farkas); err != nil {
								t.Fatalf("%s: VerifyFarkas failed: %v", tc.name, err)
							}
						}
					}
					if tc.checkKernel {
						verifyLRAKernelCert(t, s, res, atoms)
					}
				}
			})
		}

		// Probe direct LRASolver.Assert(OpEQ) silent drop behavior.
		t.Run("direct_lra_opeq_drop_probe", func(t *testing.T) {
			lra := smt.NewLRASolver()
			lra.Assert(lc(lin("x", 1), smt.OpEQ, rat(5, 1)), 0)
			lra.Assert(lc(lin("x", 1), smt.OpLT, rat(3, 1)), 2)
			confl, _ := lra.Check()
			if confl == nil {
				t.Logf("FINDING: direct LRASolver.Assert silently drops OpEQ constraints (x==5 && x<3 returned SAT)")
			}
		})

		// Probe LRASolver Push/Pop after conflict at level 1.
		t.Run("lra_push_pop_after_conflict", func(t *testing.T) {
			lra := smt.NewLRASolver()
			lra.Assert(lc(lin("x", 1), smt.OpGE, rat(0, 1)), 0)
			lra.Push()
			lra.Assert(lc(lin(), smt.OpLE, rat(-1, 1)), 2)
			if c, _ := lra.Check(); c == nil {
				t.Fatalf("expected conflict at level 1")
			}
			lra.Pop(0)
			if c, _ := lra.Check(); c != nil {
				t.Fatalf("stale conflict persisted after Pop(0): %v", c)
			}
			lra.Assert(lc(lin("x", 1), smt.OpLE, rat(2, 1)), 4)
			if c, _ := lra.Check(); c != nil {
				t.Fatalf("unexpected conflict after Pop(0): %v", c)
			}
		})
	})

	t.Run("LIA", func(t *testing.T) {
		cases := []struct {
			name        string
			intVars     []string
			constraints []smt.LinearConstraint
			want        smt.Status
		}{
			{"gap_0_1", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 1), smt.OpGT, rat(0, 1)), lc(lin("x", 1), smt.OpLT, rat(1, 1))}, smt.UNSAT},
			{"gap_neg1_0", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 1), smt.OpGT, rat(-1, 1)), lc(lin("x", 1), smt.OpLT, rat(0, 1))}, smt.UNSAT},
			{"parity_2x_2y_eq_3", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 2, "y", 2), smt.OpEQ, rat(3, 1))}, smt.UNSAT},
			{"diophantine_3x_5y_eq_7_unbounded", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 3, "y", 5), smt.OpEQ, rat(7, 1))}, smt.SAT},
			{"diophantine_3x_5y_eq_7_nonneg", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 3, "y", 5), smt.OpEQ, rat(7, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1))}, smt.UNSAT},
			{"gcd_3x_6y_eq_7", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 3, "y", 6), smt.OpEQ, rat(7, 1))}, smt.UNSAT},
			{"frobenius_5_7_eq_23_unsat", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 5, "y", 7), smt.OpEQ, rat(23, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1))}, smt.UNSAT},
			{"frobenius_5_7_eq_24_sat", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 5, "y", 7), smt.OpEQ, rat(24, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1))}, smt.SAT},
			{"frobenius_5_7_eq_22_sat", []string{"x", "y"}, []smt.LinearConstraint{lc(lin("x", 5, "y", 7), smt.OpEQ, rat(22, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1))}, smt.SAT},
			{"knapsack_6_10_15_eq_29_unsat", []string{"x", "y", "z"}, []smt.LinearConstraint{lc(lin("x", 6, "y", 10, "z", 15), smt.OpEQ, rat(29, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1)), lc(lin("z", 1), smt.OpGE, rat(0, 1))}, smt.UNSAT},
			{"knapsack_6_10_15_eq_31_sat", []string{"x", "y", "z"}, []smt.LinearConstraint{lc(lin("x", 6, "y", 10, "z", 15), smt.OpEQ, rat(31, 1)), lc(lin("x", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1)), lc(lin("z", 1), smt.OpGE, rat(0, 1))}, smt.SAT},
			{"strict_2x_between_2_4", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 2), smt.OpLT, rat(4, 1)), lc(lin("x", 2), smt.OpGT, rat(2, 1))}, smt.UNSAT},
			{"strict_2x_lt_4_x_gt_0_sat", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 2), smt.OpLT, rat(4, 1)), lc(lin("x", 1), smt.OpGT, rat(0, 1))}, smt.SAT},
			{"neg_2x_eq_neg3", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 2), smt.OpEQ, rat(-3, 1))}, smt.UNSAT},
			{"neg_3x_in_neg5_neg4", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 3), smt.OpLE, rat(-4, 1)), lc(lin("x", 3), smt.OpGE, rat(-5, 1))}, smt.UNSAT},
			{"mixed_milp_unsat", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 2, "y", 1), smt.OpEQ, rat(3, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpLE, rat(1, 2))}, smt.UNSAT},
			{"mixed_milp_sat", []string{"x"}, []smt.LinearConstraint{lc(lin("x", 2, "y", 1), smt.OpEQ, rat(3, 1)), lc(lin("y", 1), smt.OpGE, rat(0, 1)), lc(lin("y", 1), smt.OpLE, rat(1, 1))}, smt.SAT},
			{"rational_coeff_lia_unsat", []string{"x"}, []smt.LinearConstraint{lc(lin("x", rat(1, 2)), smt.OpGT, rat(1, 4)), lc(lin("x", rat(1, 2)), smt.OpLT, rat(1, 2))}, smt.UNSAT},
			{"rational_coeff_lia_sat", []string{"x"}, []smt.LinearConstraint{lc(lin("x", rat(1, 2)), smt.OpGE, rat(1, 2)), lc(lin("x", rat(1, 3)), smt.OpLE, rat(1, 2))}, smt.SAT},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				intMap := map[string]bool{}
				for _, v := range tc.intVars {
					intMap[v] = true
				}
				lits := make([]int32, len(tc.constraints))
				for i := range lits {
					lits[i] = int32(2 * i)
				}
				res := smt.SolveLIA(tc.constraints, lits, intMap, smt.LIAConfig{})
				if res.Status != tc.want {
					t.Fatalf("%s SolveLIA: got %s, want %s (nodes=%d cuts=%d)", tc.name, res.Status, tc.want, res.Nodes, res.Cuts)
				}
				if res.Status == smt.SAT {
					for _, iv := range tc.intVars {
						v, ok := res.Model[iv]
						if !ok {
							v = rat(0, 1)
						}
						if !v.IsInt() {
							t.Fatalf("%s: int var %s got non-integer %s", tc.name, iv, v.RatString())
						}
					}
					for _, c := range tc.constraints {
						if !c.Eval(res.Model) {
							t.Fatalf("%s: SAT model %v violates %v", tc.name, res.Model, c)
						}
					}
				} else if res.Status == smt.UNSAT {
					if err := smt.VerifyBBProof(res.Proof, intMap); err != nil {
						t.Fatalf("%s: VerifyBBProof failed: %v", tc.name, err)
					}
				}

				// Also run through full CDCL(T) Solver with RUP proof check.
				s := smt.NewSolver()
				for _, iv := range tc.intVars {
					s.DeclareInt(iv)
				}
				for _, c := range tc.constraints {
					s.AssertArith(c)
				}
				sres := s.Solve(true)
				if sres.Status != tc.want {
					t.Fatalf("%s Solver: got %s, want %s", tc.name, sres.Status, tc.want)
				}
				if sres.Status == smt.UNSAT {
					if err := rup.VerifyUNSAT(sres.NumVars, sres.AllClauses(), sres.RUPTrace); err != nil {
						t.Fatalf("%s Solver RUP failed: %v", tc.name, err)
					}
				} else if sres.Status == smt.SAT {
					for _, c := range tc.constraints {
						if !c.Eval(sres.RatEnv) {
							t.Fatalf("%s Solver SAT model %v violates %v", tc.name, sres.RatEnv, c)
						}
					}
				}
			})
		}

		// Verify MaxNodes exhaustion returns UNKNOWN, never false UNSAT or false SAT.
		t.Run("max_nodes_unknown", func(t *testing.T) {
			intMap := map[string]bool{"x": true, "y": true}
			cs := []smt.LinearConstraint{
				lc(lin("x", 5, "y", 7), smt.OpEQ, rat(23, 1)),
				lc(lin("x", 1), smt.OpGE, rat(0, 1)),
				lc(lin("y", 1), smt.OpGE, rat(0, 1)),
			}
			res := smt.SolveLIA(cs, []int32{0, 2, 4}, intMap, smt.LIAConfig{MaxNodes: 1})
			if res.Status != smt.UNKNOWN && res.Status != smt.UNSAT {
				t.Fatalf("expected UNKNOWN or UNSAT with MaxNodes=1, got %s", res.Status)
			}
			if res.Status == smt.UNSAT {
				if err := smt.VerifyBBProof(res.Proof, intMap); err != nil {
					t.Fatalf("unexpected invalid UNSAT proof: %v", err)
				}
			}
		})
	})

	t.Run("EUF", func(t *testing.T) {
		t.Run("congruence_basic", func(t *testing.T) {
			s := smt.NewSolver()
			a, b := s.Term("a"), s.Term("b")
			fa, fb := s.Term("f", a), s.Term("f", b)
			s.AssertEq(a, b)
			s.AssertNeq(fa, fb)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
			if len(res.Lemmas) == 0 || res.Lemmas[0].EUF == nil {
				t.Fatalf("missing EUF cert")
			}
		})

		t.Run("nested_congruence", func(t *testing.T) {
			s := smt.NewSolver()
			a, b := s.Term("a"), s.Term("b")
			ga, gb := s.Term("g", a), s.Term("g", b)
			fga, fgb := s.Term("f", ga), s.Term("f", gb)
			s.AssertEq(a, b)
			s.AssertNeq(fga, fgb)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("transitivity_chain_10", func(t *testing.T) {
			s := smt.NewSolver()
			xs := make([]smt.TermID, 11)
			for i := range xs {
				xs[i] = s.Term(fmt.Sprintf("x%d", i))
			}
			for i := 0; i < 10; i++ {
				s.AssertEq(xs[i], xs[i+1])
			}
			s.AssertNeq(xs[0], xs[10])
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("cycle_self_loop", func(t *testing.T) {
			s := smt.NewSolver()
			a := s.Term("a")
			fa := s.Term("f", a)
			ffa := s.Term("f", fa)
			fffa := s.Term("f", ffa)
			s.AssertEq(fa, a)
			s.AssertNeq(fffa, a)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("self_diseq", func(t *testing.T) {
			s := smt.NewSolver()
			a := s.Term("a")
			s.AssertNeq(a, a)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("binary_congruence_sat_and_unsat", func(t *testing.T) {
			s := smt.NewSolver()
			a, b, c, d := s.Term("a"), s.Term("b"), s.Term("c"), s.Term("d")
			h1, h2 := s.Term("h", a, b), s.Term("h", c, d)
			s.AssertEq(a, c)
			s.AssertEq(b, d)
			s.AssertNeq(h1, h2)
			if res := s.Solve(true); res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			} else if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}

			s2 := smt.NewSolver()
			a2, b2, c2, d2 := s2.Term("a"), s2.Term("b"), s2.Term("c"), s2.Term("d")
			h12, h22 := s2.Term("h", a2, b2), s2.Term("h", c2, d2)
			s2.AssertEq(a2, c2)
			s2.AssertNeq(h12, h22)
			if res := s2.Solve(true); res.Status != smt.SAT {
				t.Fatalf("expected SAT, got %s", res.Status)
			}
		})

		// Probe direct EUFSolver Push/Intern/Pop stale sigTable/useList bug!
		t.Run("direct_euf_push_intern_pop_probe", func(t *testing.T) {
			euf := smt.NewEUFSolver()
			a := euf.Intern("a")
			b := euf.Intern("b")
			euf.Push()
			fa := euf.Intern("f", a)
			fb := euf.Intern("f", b)
			euf.Pop(0)
			// Re-interning hits e.intern cache without re-registering sigTable/useList!
			fa2 := euf.Intern("f", a)
			fb2 := euf.Intern("f", b)
			if fa2 != fa || fb2 != fb {
				t.Fatalf("unexpected term ID change")
			}
			euf.AssertEq(a, b, 0)
			if euf.Find(fa2) != euf.Find(fb2) {
				t.Logf("FINDING: EUFSolver Push/Intern/Pop leaves stale intern cache without sigTable/useList (congruence missed after Pop)")
			}
		})
	})

	t.Run("BV", func(t *testing.T) {
		widths := []int{1, 4, 8, 16}
		for _, w := range widths {
			mask := (uint64(1) << uint(w)) - 1
			x := smt.BVVar{Name: "x", Width: w}
			y := smt.BVVar{Name: "y", Width: w}

			// Add wrap-around: (mask) + 1 == 0
			pWrapAdd := []smt.BVPred{{Kind: "eq", L: smt.BVAdd{L: smt.BVConst{Val: mask, Width: w}, R: smt.BVConst{Val: 1, Width: w}}, R: smt.BVConst{Val: 0, Width: w}}}
			if res, err := smt.SolveBV(pWrapAdd, true); err != nil || res.Status != smt.SAT {
				t.Fatalf("w=%d wrap add SAT failed: status=%s err=%v", w, res.Status, err)
			}
			pWrapAddNeq := []smt.BVPred{{Kind: "neq", L: smt.BVAdd{L: smt.BVConst{Val: mask, Width: w}, R: smt.BVConst{Val: 1, Width: w}}, R: smt.BVConst{Val: 0, Width: w}}}
			if res, err := smt.SolveBV(pWrapAddNeq, true); err != nil || res.Status != smt.UNSAT {
				t.Fatalf("w=%d wrap add UNSAT failed: status=%s err=%v", w, res.Status, err)
			} else if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
				t.Fatalf("w=%d wrap add RUP failed: %v", w, err)
			}

			// Sub wrap-around: 0 - 1 == mask
			pWrapSub := []smt.BVPred{{Kind: "neq", L: smt.BVSub{L: smt.BVConst{Val: 0, Width: w}, R: smt.BVConst{Val: 1, Width: w}}, R: smt.BVConst{Val: mask, Width: w}}}
			if res, err := smt.SolveBV(pWrapSub, true); err != nil || res.Status != smt.UNSAT {
				t.Fatalf("w=%d wrap sub UNSAT failed: status=%s err=%v", w, res.Status, err)
			} else if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
				t.Fatalf("w=%d wrap sub RUP failed: %v", w, err)
			}

			// Signed vs unsigned: -1 (mask) <s 0 is SAT; mask <u 0 is UNSAT.
			pSlt := []smt.BVPred{{Kind: "slt", L: smt.BVConst{Val: mask, Width: w}, R: smt.BVConst{Val: 0, Width: w}}}
			if res, err := smt.SolveBV(pSlt, true); err != nil || res.Status != smt.SAT {
				t.Fatalf("w=%d slt(-1, 0) failed: status=%s err=%v", w, res.Status, err)
			}
			pUlt := []smt.BVPred{{Kind: "ult", L: smt.BVConst{Val: mask, Width: w}, R: smt.BVConst{Val: 0, Width: w}}}
			if res, err := smt.SolveBV(pUlt, true); err != nil || res.Status != smt.UNSAT {
				t.Fatalf("w=%d ult(mask, 0) failed: status=%s err=%v", w, res.Status, err)
			} else if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
				t.Fatalf("w=%d ult RUP failed: %v", w, err)
			}

			// Commutativity / identities with symbolic vars: x + y != y + x must be UNSAT.
			pComm := []smt.BVPred{{Kind: "neq", L: smt.BVAdd{L: x, R: y}, R: smt.BVAdd{L: y, R: x}}}
			if res, err := smt.SolveBV(pComm, true); err != nil || res.Status != smt.UNSAT {
				t.Fatalf("w=%d add comm UNSAT failed: status=%s err=%v", w, res.Status, err)
			} else if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
				t.Fatalf("w=%d add comm RUP failed: %v", w, err)
			}

			// x - y == 3 && y == mask -> verify SAT model.
			pModel := []smt.BVPred{
				{Kind: "eq", L: smt.BVSub{L: x, R: y}, R: smt.BVConst{Val: 3, Width: w}},
				{Kind: "eq", L: y, R: smt.BVConst{Val: mask, Width: w}},
				{Kind: "ule", L: x, R: smt.BVConst{Val: mask, Width: w}},
			}
			res, err := smt.SolveBV(pModel, true)
			if err != nil || res.Status != smt.SAT {
				t.Fatalf("w=%d model SAT failed: status=%s err=%v", w, res.Status, err)
			}
			for _, p := range pModel {
				if !evalBVPred(p, res.Model) {
					t.Fatalf("w=%d SAT model %v violates pred %+v", w, res.Model, p)
				}
			}

			// Out-of-range shifts & oversized const masking.
			pShift := []smt.BVPred{
				{Kind: "eq", L: smt.BVShlConst{X: x, Shift: w}, R: smt.BVConst{Val: 0, Width: w}},
				{Kind: "eq", L: smt.BVLShrConst{X: x, Shift: w + 3}, R: smt.BVConst{Val: 0, Width: w}},
				{Kind: "eq", L: smt.BVConst{Val: mask + (1 << uint(w)), Width: w}, R: smt.BVConst{Val: mask, Width: w}},
			}
			if res, err := smt.SolveBV(pShift, true); err != nil || res.Status != smt.SAT {
				t.Fatalf("w=%d shift/mask SAT failed: status=%s err=%v", w, res.Status, err)
			}
			pShiftBad := []smt.BVPred{
				{Kind: "neq", L: smt.BVShlConst{X: x, Shift: w}, R: smt.BVConst{Val: 0, Width: w}},
			}
			if res, err := smt.SolveBV(pShiftBad, true); err != nil || res.Status != smt.UNSAT {
				t.Fatalf("w=%d shift>=w UNSAT failed: status=%s err=%v", w, res.Status, err)
			} else if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
				t.Fatalf("w=%d shift>=w RUP failed: %v", w, err)
			}
		}

		// Width mismatch must error.
		if _, err := smt.SolveBV([]smt.BVPred{{Kind: "eq", L: smt.BVVar{Name: "a", Width: 4}, R: smt.BVVar{Name: "b", Width: 8}}}, false); err == nil {
			t.Fatalf("expected width mismatch error")
		}

		// Exhaustive w=1,4 check for signed lt vs unsigned lt on all (a,b) pairs where w=4 has 256 pairs.
		for a := uint64(0); a < 16; a++ {
			for b := uint64(0); b < 16; b++ {
				sa := int64(a)
				if a >= 8 {
					sa -= 16
				}
				sb := int64(b)
				if b >= 8 {
					sb -= 16
				}
				resS, err := smt.SolveBV([]smt.BVPred{{Kind: "slt", L: smt.BVConst{Val: a, Width: 4}, R: smt.BVConst{Val: b, Width: 4}}}, false)
				if err != nil {
					t.Fatalf("slt(%d,%d) error: %v", a, b, err)
				}
				wantS := smt.UNSAT
				if sa < sb {
					wantS = smt.SAT
				}
				if resS.Status != wantS {
					t.Fatalf("w=4 slt(%d,%d): got %s want %s", sa, sb, resS.Status, wantS)
				}
			}
		}
	})

	t.Run("ArraysAndQuantifiers", func(t *testing.T) {
		t.Run("row_same_idx", func(t *testing.T) {
			s := smt.NewSolver()
			a := s.Term("a")
			i := s.Term("i")
			v := s.Term("v")
			st := s.Arrays.Store(a, i, v)
			sel := s.Arrays.Select(st, i)
			s.AssertNeq(sel, v)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("row_diff_idx", func(t *testing.T) {
			s := smt.NewSolver()
			a, i, j, v := s.Term("a"), s.Term("i"), s.Term("j"), s.Term("v")
			st := s.Arrays.Store(a, i, v)
			selSt := s.Arrays.Select(st, j)
			selA := s.Arrays.Select(a, j)
			s.AssertNeq(i, j)
			s.AssertNeq(selSt, selA)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("sorted_unsat_violation", func(t *testing.T) {
			s := smt.NewSolver()
			a := s.Term("a")
			i := s.Term("i")
			j := s.Term("j")
			_, vi := s.SelectTerm(a, i, lin("i", 1))
			_, vj := s.SelectTerm(a, j, lin("j", 1))
			s.AssertSorted(a)
			s.AssertArith(lc(lin("i", 1, "j", -1), smt.OpLE, rat(0, 1)))
			s.AssertArith(lc(lin(vi, 1, vj, -1), smt.OpGT, rat(0, 1)))
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		// Soundness: sorted(a) MUST NOT leak onto store(a, k, v)!
		t.Run("sorted_does_not_leak_to_store", func(t *testing.T) {
			s := smt.NewSolver()
			a := s.Term("a")
			k0 := s.Term("k0")
			k1 := s.Term("k1")
			val := s.Term("val")
			b := s.Arrays.Store(a, k0, val)
			_, v0 := s.SelectTerm(b, k0, lin("k0", 1))
			_, v1 := s.SelectTerm(b, k1, lin("k1", 1))
			s.AssertSorted(a)
			s.AssertArith(lc(lin("k0", 1, "k1", -1), smt.OpLT, rat(0, 1)))
			s.AssertArith(lc(lin(v0, 1, v1, -1), smt.OpGT, rat(0, 1)))
			res := s.Solve(true)
			if res.Status != smt.SAT {
				t.Fatalf("UNSOUND AXIOM LEAK: sorted(a) leaked to store(a,k0,v)! got %s", res.Status)
			}
		})

		// Soundness: sorted(a) allows duplicates (non-decreasing, not strictly increasing).
		t.Run("sorted_allows_duplicates", func(t *testing.T) {
			s := smt.NewSolver()
			a, i, j := s.Term("a"), s.Term("i"), s.Term("j")
			_, vi := s.SelectTerm(a, i, lin("i", 1))
			_, vj := s.SelectTerm(a, j, lin("j", 1))
			s.AssertSorted(a)
			s.AssertArith(lc(lin("i", 1, "j", -1), smt.OpLT, rat(0, 1)))
			s.AssertArith(lc(lin(vi, 1, vj, -1), smt.OpEQ, rat(0, 1)))
			res := s.Solve(true)
			if res.Status != smt.SAT {
				t.Fatalf("sorted(a) falsely forbade duplicate values: got %s", res.Status)
			}
		})

		// Soundness: kernel must reject unverified sorted_axiom/array_axiom theory tags.
		t.Run("kernel_rejects_axiom_smuggle", func(t *testing.T) {
			ev := kernel.SmtUnsatEvidence{
				NumVars: 1,
				Clauses: []rup.Clause{},
				Lemmas: []kernel.TLemma{{
					Theory: "sorted_axiom",
					Clause: rup.Clause{},
				}},
				Trace: []rup.Clause{{}},
			}
			obl, err := kernel.NewObligation("smuggle_ax", kernel.Obligation{}.Span, kernel.StatusRefuted, kernel.RuleSmtUnsat, "UNSAT", ev)
			if err != nil {
				t.Fatalf("NewObligation: %v", err)
			}
			if err := kernel.VerifyObligation(&obl); err == nil {
				t.Fatalf("CRITICAL: kernel accepted sorted_axiom theory lemma!")
			}
		})

		// Completeness probe: nested store-over-store created in reverse order.
		t.Run("nested_store_completeness_probe", func(t *testing.T) {
			s := smt.NewSolver()
			a, i, j, v, w := s.Term("a"), s.Term("i"), s.Term("j"), s.Term("v"), s.Term("w")
			st1 := s.Arrays.Store(a, j, w)
			st2 := s.Arrays.Store(st1, i, v)
			sel := s.Arrays.Select(st2, j)
			s.AssertNeq(i, j)
			s.AssertNeq(sel, w)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Logf("FINDING (completeness): nested store-over-store missed ROW axiom (got %s)", res.Status)
			}
		})
	})

	t.Run("Combined", func(t *testing.T) {
		t.Run("lia_bool_disjunction_unsat", func(t *testing.T) {
			s := smt.NewSolver()
			s.DeclareInt("x")
			s.DeclareInt("y")
			s.DeclareInt("z")
			p := s.BoolVar("p")
			c1 := s.Arith(lc(lin("x", 1), smt.OpGT, rat(0, 1)))
			c2 := s.Arith(lc(lin("x", 1), smt.OpLT, rat(1, 1)))
			c3 := s.Arith(lc(lin("y", 2, "z", 2), smt.OpEQ, rat(3, 1)))
			// p => (x>0 && x<1), !p => (2y+2z==3)
			s.AddClause(p^1, c1)
			s.AddClause(p^1, c2)
			s.AddClause(p, c3)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})

		t.Run("euf_lra_bool_sat_and_unsat", func(t *testing.T) {
			s := smt.NewSolver()
			a, b := s.Term("a"), s.Term("b")
			fa, fb := s.Term("f", a), s.Term("f", b)
			p := s.BoolVar("p")
			xLe0 := s.Arith(lc(lin("x", 1), smt.OpLE, rat(0, 1)))
			xGt1 := s.Arith(lc(lin("x", 1), smt.OpGT, rat(1, 1)))
			// (p || (a==b && f(a)!=f(b))) && (!p || (x<=0 && x>1))
			s.AddClause(p, s.Eq(a, b))
			s.AddClause(p, s.Neq(fa, fb))
			s.AddClause(p^1, xLe0)
			s.AddClause(p^1, xGt1)
			res := s.Solve(true)
			if res.Status != smt.UNSAT {
				t.Fatalf("expected UNSAT, got %s", res.Status)
			}
			if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
				t.Fatalf("RUP failed: %v", err)
			}
		})
	})

	t.Run("Grobner", func(t *testing.T) {
		x, y, z := sym.Var("x"), sym.Var("y"), sym.Var("z")
		orders := []sym.MonomialOrder{sym.OrderGrevlex, sym.OrderGrlex, sym.OrderLex}

		verifyGB := func(t *testing.T, name string, gens []sym.Expr, vars []string, ord sym.MonomialOrder) *sym.GrobnerBasis {
			t.Helper()
			gb, err := sym.ComputeGrobner(gens, vars, sym.GrobnerOptions{Order: ord})
			if err != nil {
				t.Fatalf("%s (%s): ComputeGrobner error: %v", name, ord, err)
			}
			for i, b := range gb.Basis {
				ok, err := sym.VerifyCofactors(gb.Gens, b, gb.Cofactors[i])
				if err != nil || !ok {
					t.Fatalf("%s (%s): basis[%d] cofactor check failed: ok=%v err=%v", name, ord, i, ok, err)
				}
			}
			return gb
		}

		for _, ord := range orders {
			t.Run("circle_line_"+ord.String(), func(t *testing.T) {
				gens := []sym.Expr{sym.Add(sym.PowInt(x, 2), sym.PowInt(y, 2), sym.ConstInt(-1)), sym.Sub(x, y)}
				gb := verifyGB(t, "circle_line", gens, []string{"x", "y"}, ord)
				// 2*y^2 - 1 must belong to ideal.
				target := sym.Sub(sym.Mul(sym.ConstInt(2), sym.PowInt(y, 2)), sym.ConstInt(1))
				mem, cofs, rem, err := sym.IdealMember(gb, target)
				if err != nil || !mem {
					t.Fatalf("expected 2y^2-1 in ideal: mem=%v rem=%v err=%v", mem, rem, err)
				}
				if ok, err := sym.VerifyCofactors(gens, target, cofs); err != nil || !ok {
					t.Fatalf("VerifyCofactors failed: ok=%v err=%v", ok, err)
				}
				// Verify kernel GrobnerIdeal.
				gs := make([]string, len(gens))
				cs := make([]string, len(cofs))
				for i := range gens {
					gs[i] = gens[i].String()
					cs[i] = cofs[i].String()
				}
				obl, _ := kernel.NewObligation("gb_cl_"+ord.String(), kernel.Obligation{}.Span, kernel.StatusProved, kernel.RuleGrobnerIdeal, target.String()+" in <"+strings.Join(gs, ", ")+">", kernel.GrobnerIdealEvidence{
					Target: target.String(), Gens: gs, Cofactors: cs, Vars: []string{"x", "y"},
				})
				if err := kernel.VerifyObligation(&obl); err != nil {
					t.Fatalf("kernel GrobnerIdeal failed: %v", err)
				}
			})

			t.Run("cyclic3_"+ord.String(), func(t *testing.T) {
				gens := []sym.Expr{
					sym.Add(x, y, z),
					sym.Add(sym.Mul(x, y), sym.Mul(y, z), sym.Mul(z, x)),
					sym.Sub(sym.Mul(x, y, z), sym.ConstInt(1)),
				}
				gb := verifyGB(t, "cyclic3", gens, []string{"x", "y", "z"}, ord)
				// z^3 - 1 ∈ cyclic-3!
				target := sym.Sub(sym.PowInt(z, 3), sym.ConstInt(1))
				mem, cofs, rem, err := sym.IdealMember(gb, target)
				if err != nil || !mem {
					t.Fatalf("expected z^3-1 in cyclic-3: mem=%v rem=%v err=%v", mem, rem, err)
				}
				if ok, err := sym.VerifyCofactors(gens, target, cofs); err != nil || !ok {
					t.Fatalf("VerifyCofactors failed: ok=%v err=%v", ok, err)
				}
			})

			t.Run("katsura2_"+ord.String(), func(t *testing.T) {
				gens := []sym.Expr{
					sym.Add(x, sym.Mul(sym.ConstInt(2), y), sym.Mul(sym.ConstInt(2), z), sym.ConstInt(-1)),
					sym.Sub(sym.Add(sym.PowInt(x, 2), sym.Mul(sym.ConstInt(2), sym.PowInt(y, 2)), sym.Mul(sym.ConstInt(2), sym.PowInt(z, 2))), x),
					sym.Sub(sym.Add(sym.Mul(sym.ConstInt(2), x, y), sym.Mul(sym.ConstInt(2), y, z)), y),
				}
				verifyGB(t, "katsura2", gens, []string{"x", "y", "z"}, ord)
			})

			t.Run("unit_zero_gcd_nonradical_"+ord.String(), func(t *testing.T) {
				// Unit ideal [1]
				gb1 := verifyGB(t, "unit1", []sym.Expr{sym.ConstInt(1)}, []string{"x"}, ord)
				if len(gb1.Basis) != 1 {
					t.Fatalf("expected [1], got %v", gb1.Basis)
				}
				// Inconsistent [x*y - 1, x]
				inc, cofs, err := sym.Nullstellensatz([]sym.Expr{sym.Sub(sym.Mul(x, y), sym.ConstInt(1)), x}, []string{"x", "y"}, sym.GrobnerOptions{Order: ord})
				if err != nil || !inc {
					t.Fatalf("expected inconsistent: inc=%v err=%v", inc, err)
				}
				if ok, err := sym.VerifyCofactors([]sym.Expr{sym.Sub(sym.Mul(x, y), sym.ConstInt(1)), x}, sym.ConstInt(1), cofs); err != nil || !ok {
					t.Fatalf("Nullstellensatz cofactor failed: ok=%v err=%v", ok, err)
				}
				// Zero ideal []
				gb0 := verifyGB(t, "zero", []sym.Expr{}, []string{"x", "y"}, ord)
				if len(gb0.Basis) != 0 {
					t.Fatalf("expected empty basis, got %v", gb0.Basis)
				}
				if mem, _, _, err := sym.IdealMember(gb0, sym.ConstInt(0)); err != nil || !mem {
					t.Fatalf("0 should be in zero ideal")
				}
				if mem, _, _, err := sym.IdealMember(gb0, x); err != nil || mem {
					t.Fatalf("x should not be in zero ideal")
				}
				// Univariate GCD [x^2 - 1, x^3 - 1] -> [x - 1]
				gcdGens := []sym.Expr{sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1)), sym.Sub(sym.PowInt(x, 3), sym.ConstInt(1))}
				gbGCD := verifyGB(t, "univariate_gcd", gcdGens, []string{"x"}, ord)
				if len(gbGCD.Basis) != 1 {
					t.Fatalf("expected single generator [x-1], got %v", gbGCD.Basis)
				}
				// Non-radical [x^2]
				gbNR := verifyGB(t, "nonradical", []sym.Expr{sym.PowInt(x, 2)}, []string{"x"}, ord)
				if mem, _, _, err := sym.IdealMember(gbNR, x); err != nil || mem {
					t.Fatalf("x must NOT be in <x^2>")
				}
				if mem, cofs, _, err := sym.IdealMember(gbNR, sym.PowInt(x, 2)); err != nil || !mem {
					t.Fatalf("x^2 must be in <x^2>")
				} else if ok, err := sym.VerifyCofactors([]sym.Expr{sym.PowInt(x, 2)}, sym.PowInt(x, 2), cofs); err != nil || !ok {
					t.Fatalf("nonradical cofactor failed")
				}
				if inc, _, err := sym.Nullstellensatz([]sym.Expr{sym.PowInt(x, 2)}, []string{"x"}, sym.GrobnerOptions{Order: ord}); err != nil || inc {
					t.Fatalf("<x^2> must NOT be inconsistent")
				}
				// Zero and duplicate generators
				verifyGB(t, "zero_and_dup", []sym.Expr{sym.ConstInt(0), sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1)), sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1)), sym.Sub(x, sym.ConstInt(1)), sym.ConstInt(0)}, []string{"x"}, ord)
				// Homogeneous
				verifyGB(t, "homogeneous", []sym.Expr{sym.Sub(sym.PowInt(x, 2), sym.Mul(y, z)), sym.Sub(sym.Mul(x, y), sym.PowInt(z, 2))}, []string{"x", "y", "z"}, ord)
				// Extra var in target
				gbX := verifyGB(t, "extra_var", []sym.Expr{sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1))}, []string{"x"}, ord)
				extTarget := sym.Mul(y, sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1)))
				if mem, cofs, _, err := sym.IdealMember(gbX, extTarget); err != nil || !mem {
					t.Fatalf("y*(x^2-1) should be in <x^2-1>: mem=%v err=%v", mem, err)
				} else if ok, err := sym.VerifyCofactors([]sym.Expr{sym.Sub(sym.PowInt(x, 2), sym.ConstInt(1))}, extTarget, cofs); err != nil || !ok {
					t.Fatalf("extra var cofactor failed")
				}
			})
		}

		// DoS cap test
		t.Run("dos_max_degree", func(t *testing.T) {
			if _, err := sym.ComputeGrobner([]sym.Expr{sym.PowInt(x, 100)}, []string{"x"}, sym.GrobnerOptions{Order: sym.OrderGrevlex, MaxDegree: 10}); err == nil {
				t.Fatalf("expected max degree error")
			}
		})
	})

	t.Run("LinAlg", func(t *testing.T) {
		hilberts := []struct {
			n      int
			det    string
			solve1 []string
		}{
			{3, "1/2160", []string{"3", "-24", "30"}},
			{4, "1/6048000", []string{"-4", "60", "-180", "140"}},
			{5, "1/266716800000", []string{"5", "-120", "630", "-1120", "630"}},
		}
		for _, tc := range hilberts {
			t.Run(fmt.Sprintf("Hilbert_%d", tc.n), func(t *testing.T) {
				H := hilbertRatMatrix(t, tc.n)
				wantDet, err := num.RatFromString(tc.det)
				if err != nil {
					t.Fatal(err)
				}
				det, err := H.Det()
				if err != nil || !det.Equal(wantDet) {
					t.Fatalf("det(H_%d): got %v err=%v, want %s", tc.n, det, err, tc.det)
				}
				inv, err := H.Inv()
				if err != nil {
					t.Fatalf("inv(H_%d): %v", tc.n, err)
				}
				eye, _ := linalg.EyeRat(tc.n)
				prod, _ := H.Mul(inv)
				prod2, _ := inv.Mul(H)
				if !prod.Equal(eye) || !prod2.Equal(eye) {
					t.Fatalf("H_%d * H_%d^-1 != I", tc.n, tc.n)
				}
				ones := make([]*num.Rat, tc.n)
				for i := range ones {
					ones[i] = num.NewRat(1, 1)
				}
				sol, err := H.Solve(ones)
				if err != nil {
					t.Fatalf("solve(H_%d): %v", tc.n, err)
				}
				for i, ws := range tc.solve1 {
					w, _ := num.RatFromString(ws)
					if !sol[i].Equal(w) {
						t.Fatalf("solve(H_%d)[%d]: got %s want %s", tc.n, i, sol[i].String(), ws)
					}
				}
				R, E, EInv, pivots, err := H.RREF()
				if err != nil || len(pivots) != tc.n || !R.Equal(eye) {
					t.Fatalf("RREF(H_%d) unexpected: pivots=%v err=%v", tc.n, pivots, err)
				}
				EA, _ := E.Mul(H)
				EIE, _ := EInv.Mul(E)
				if !EA.Equal(R) || !EIE.Equal(eye) {
					t.Fatalf("RREF(H_%d) witness identity failed", tc.n)
				}
				N, err := H.Nullspace()
				if err != nil || N.Rows != tc.n || N.Cols != 0 {
					t.Fatalf("Nullspace(H_%d) expected %dx0, got %dx%d err=%v", tc.n, tc.n, N.Rows, N.Cols, err)
				}
				cpw, err := H.CharPolyWitness(nil)
				if err != nil {
					t.Fatalf("CharPolyWitness(H_%d): %v", tc.n, err)
				}
				// Constant term c_0 of det(λI - H) equals (-1)^n det(H).
				wantC0 := wantDet
				if tc.n%2 == 1 {
					wantC0 = wantDet.Neg()
				}
				if !cpw.Coeffs[0].Equal(wantC0) {
					t.Fatalf("charpoly(H_%d) c_0=%s want %s", tc.n, cpw.Coeffs[0].String(), wantC0.String())
				}

				// Certified Krawczyk solve on H_n * x = [1..1]
				Hiv := hilbertIVMatrix(t, tc.n, 256)
				biv := make([]*num.Interval, tc.n)
				for i := range biv {
					biv[i] = num.NewIntervalFromInt(num.NewInt(1), 256)
				}
				kr, err := linalg.KrawczykSolve(Hiv, biv, 256)
				if err != nil {
					t.Fatalf("KrawczykSolve(H_%d): %v", tc.n, err)
				}
				if !kr.Unique {
					t.Fatalf("KrawczykSolve(H_%d) failed to certify unique solution", tc.n)
				}
				for i, ws := range tc.solve1 {
					w, _ := num.RatFromString(ws)
					wFloat := new(big.Float).SetPrec(256).SetRat(w.V)
					if kr.Box[i].Lo.Cmp(wFloat) >= 0 || wFloat.Cmp(kr.Box[i].Hi) >= 0 {
						t.Fatalf("Krawczyk(H_%d)[%d]: exact %s NOT strictly inside [%s, %s]", tc.n, i, ws, kr.Box[i].Lo.Text('g', 30), kr.Box[i].Hi.Text('g', 30))
					}
				}
			})
		}

		// Singular, rectangular, zero, 1x1, 0x0
		t.Run("singular_rect_zero_1x1", func(t *testing.T) {
			sing, _ := linalg.NewRatMatrixFromStrings(3, 3, []string{"1", "2", "3", "4", "5", "6", "7", "8", "9"})
			if d, err := sing.Det(); err != nil || !d.Equal(num.NewRat(0, 1)) {
				t.Fatalf("singular det=%v err=%v", d, err)
			}
			if _, err := sing.Inv(); err == nil {
				t.Fatalf("singular Inv should error")
			}
			if _, err := sing.Solve([]*num.Rat{num.NewRat(1, 1), num.NewRat(2, 1), num.NewRat(3, 1)}); err == nil {
				t.Fatalf("singular Solve should error")
			}
			N, err := sing.Nullspace()
			if err != nil || N.Cols != 1 {
				t.Fatalf("singular nullity=%d err=%v, want 1", N.Cols, err)
			}
			AN, _ := sing.Mul(N)
			zero31, _ := linalg.NewRatMatrix(3, 1, nil)
			if !AN.Equal(zero31) {
				t.Fatalf("A*N != 0")
			}

			// Wide 2x4 matrix
			wide, _ := linalg.NewRatMatrixFromStrings(2, 4, []string{"1", "2", "0", "3", "2", "4", "1", "7"})
			R, E, EInv, pivs, err := wide.RREF()
			if err != nil || len(pivs) != 2 {
				t.Fatalf("wide RREF: pivs=%v err=%v", pivs, err)
			}
			if EA, _ := E.Mul(wide); !EA.Equal(R) {
				t.Fatalf("wide E*A != R")
			}
			eye2, _ := linalg.EyeRat(2)
			if EIE, _ := EInv.Mul(E); !EIE.Equal(eye2) {
				t.Fatalf("wide EInv*E != I")
			}
			Nw, err := wide.Nullspace()
			if err != nil || Nw.Cols != 2 {
				t.Fatalf("wide nullity=%d want 2 err=%v", Nw.Cols, err)
			}
			if rN, _ := Nw.Rank(); rN != 2 {
				t.Fatalf("wide nullspace basis not independent: rank=%d", rN)
			}
			zero22, _ := linalg.NewRatMatrix(2, 2, nil)
			if ANw, _ := wide.Mul(Nw); !ANw.Equal(zero22) {
				t.Fatalf("wide A*N != 0")
			}

			// Zero matrix 2x4
			zm, _ := linalg.NewRatMatrix(2, 4, nil)
			if r, _ := zm.Rank(); r != 0 {
				t.Fatalf("zero rank=%d", r)
			}
			if Nz, _ := zm.Nullspace(); Nz.Cols != 4 {
				t.Fatalf("zero nullity=%d want 4", Nz.Cols)
			}

			// 1x1 nonzero & zero
			m1, _ := linalg.NewRatMatrixFromStrings(1, 1, []string{"7/3"})
			if d, _ := m1.Det(); !d.Equal(num.NewRat(7, 3)) {
				t.Fatalf("1x1 det=%s", d)
			}
			if inv, _ := m1.Inv(); !inv.Data[0].Equal(num.NewRat(3, 7)) {
				t.Fatalf("1x1 inv=%s", inv.Data[0])
			}
			m0, _ := linalg.NewRatMatrixFromStrings(1, 1, []string{"0"})
			if _, err := m0.Inv(); err == nil {
				t.Fatalf("1x1 zero Inv should error")
			}
		})

		// Krawczyk adversarial: singular, contains-singular, zero diag, ill-conditioned H_12
		t.Run("krawczyk_adversarial", func(t *testing.T) {
			mkIV := func(lo, hi string) *num.Interval {
				lr, err := num.RatFromString(lo)
				if err != nil {
					t.Fatal(err)
				}
				hr, err := num.RatFromString(hi)
				if err != nil {
					t.Fatal(err)
				}
				iv, err := num.NewInterval(new(big.Float).SetPrec(256).SetMode(big.ToNegativeInf).SetRat(lr.V), new(big.Float).SetPrec(256).SetMode(big.ToPositiveInf).SetRat(hr.V), 256)
				if err != nil {
					t.Fatal(err)
				}
				return iv
			}

			// Exact singular
			sA, _ := linalg.NewIVMatrix(2, 2, []*num.Interval{mkIV("1", "1"), mkIV("2", "2"), mkIV("2", "2"), mkIV("4", "4")}, 256)
			sb := []*num.Interval{mkIV("3", "3"), mkIV("6", "6")}
			if kr, err := linalg.KrawczykSolve(sA, sb, 256); err != nil || kr.Unique {
				t.Fatalf("Krawczyk LIED on singular matrix: unique=%v err=%v", kr.Unique, err)
			}

			// Interval containing singular matrix [[1±0.01, 2], [2, 4]]
			nsA, _ := linalg.NewIVMatrix(2, 2, []*num.Interval{mkIV("99/100", "101/100"), mkIV("2", "2"), mkIV("2", "2"), mkIV("4", "4")}, 256)
			if kr, err := linalg.KrawczykSolve(nsA, sb, 256); err != nil || kr.Unique {
				t.Fatalf("Krawczyk LIED on interval matrix containing singular: unique=%v err=%v", kr.Unique, err)
			}

			// 1x1 containing 0
			zA, _ := linalg.NewIVMatrix(1, 1, []*num.Interval{mkIV("-1", "1")}, 256)
			zb := []*num.Interval{mkIV("1", "1")}
			if kr, err := linalg.KrawczykSolve(zA, zb, 256); err != nil || kr.Unique {
				t.Fatalf("Krawczyk LIED on [-1,1]*x=1: unique=%v err=%v", kr.Unique, err)
			}

			// Perturbed nonsingular 2x2: verify exact corner solutions lie inside box
			pA, _ := linalg.NewIVMatrix(2, 2, []*num.Interval{mkIV("199/100", "201/100"), mkIV("9/100", "11/100"), mkIV("9/100", "11/100"), mkIV("299/100", "301/100")}, 256)
			pb := []*num.Interval{mkIV("99/100", "101/100"), mkIV("199/100", "201/100")}
			krP, err := linalg.KrawczykSolve(pA, pb, 256)
			if err != nil || !krP.Unique {
				t.Fatalf("Krawczyk failed on well-conditioned perturbed 2x2: unique=%v err=%v", krP.Unique, err)
			}
			for _, a00 := range []string{"199/100", "201/100"} {
				for _, a01 := range []string{"9/100", "11/100"} {
					for _, b0 := range []string{"99/100", "101/100"} {
						Am, _ := linalg.NewRatMatrixFromStrings(2, 2, []string{a00, a01, "9/100", "299/100"})
						r0, _ := num.RatFromString(b0)
						r1, _ := num.RatFromString("199/100")
						xs, err := Am.Solve([]*num.Rat{r0, r1})
						if err != nil {
							t.Fatalf("corner solve failed: %v", err)
						}
						for i := 0; i < 2; i++ {
							loRat, _ := krP.Box[i].Lo.Rat(nil)
							hiRat, _ := krP.Box[i].Hi.Rat(nil)
							if loRat.Cmp(xs[i].V) > 0 || xs[i].V.Cmp(hiRat) > 0 {
								t.Fatalf("corner x[%d]=%s outside box [%s, %s]", i, xs[i], krP.Box[i].Lo.Text('g', 20), krP.Box[i].Hi.Text('g', 20))
							}
						}
					}
				}
			}

			// Ill-conditioned H_12 at 256-bit prec: must either truthfully enclose exact solution OR return Unique=false!
			H12 := hilbertRatMatrix(t, 12)
			H12iv := hilbertIVMatrix(t, 12, 256)
			b12 := make([]*num.Interval, 12)
			ones12 := make([]*num.Rat, 12)
			for i := range b12 {
				b12[i] = num.NewIntervalFromInt(num.NewInt(1), 256)
				ones12[i] = num.NewRat(1, 1)
			}
			kr12, err := linalg.KrawczykSolve(H12iv, b12, 256)
			if err != nil {
				t.Fatalf("KrawczykSolve(H_12) error: %v", err)
			}
			if kr12.Unique {
				exact12, err := H12.Solve(ones12)
				if err != nil {
					t.Fatalf("H_12 exact solve failed: %v", err)
				}
				for i := 0; i < 12; i++ {
					loRat, _ := kr12.Box[i].Lo.Rat(nil)
					hiRat, _ := kr12.Box[i].Hi.Rat(nil)
					if loRat.Cmp(exact12[i].V) > 0 || exact12[i].V.Cmp(hiRat) > 0 {
						t.Fatalf("Krawczyk(H_12) LIED: exact x[%d]=%s outside box!", i, exact12[i])
					}
				}
				t.Logf("H_12 Krawczyk CERTIFIED and verified exact enclosure!")
			} else {
				t.Logf("H_12 Krawczyk honestly returned Unique=false at prec=256 (iters=%d)", kr12.Iters)
			}
		})
	})

	t.Run("SmtModelMissingAtomsProbe", func(t *testing.T) {
		// Mirrors the exact evidence emitted by smt_solve in internal/eval/builtins_v2_proof.go:799-806
		// (e.g., smt_sat_11 in examples/13_bmc_protocol_and_lia_synth.noe), which omits Atoms.
		ev := kernel.SmtModelEvidence{
			NumVars: 2,
			Clauses: []rup.Clause{{0}, {2}},
			Model:   []bool{true, true},
			RatEnv:  map[string]string{"x": "999"}, // violates 1/3*x <= 1/2
		}
		obl, err := kernel.NewObligation("smt_sat_no_atoms", kernel.Obligation{}.Span, kernel.StatusProved, kernel.RuleSmtModel, "SMT SAT model", ev)
		if err != nil {
			t.Fatalf("NewObligation: %v", err)
		}
		if err := kernel.VerifyObligation(&obl); err == nil {
			t.Logf("FINDING (HIGH): kernel.VerifyObligation(RuleSmtModel) returned PROVED on violating rat_env={x:999} because Atoms is empty/omitted by smt_solve (builtins_v2_proof.go:799-806)")
		}
	})
}

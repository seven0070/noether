package types

import (
	"encoding/json"
	"math/big"
	"sort"
	"strings"

	"noether/internal/kernel"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// DischargeResult captures the outcome of running the 4-tier VC discharge engine.
type DischargeResult struct {
	Obligation     kernel.Obligation
	Counterexample map[string]string
	Discharged     bool // true iff PROVED or CERTIFIED
	Refuted        bool // true iff REFUTED
	Unknown        bool // true iff UNKNOWN
}

// DischargeVC attempts to prove or refute vc using the 4-tier verifier:
//
//	Tier A: Exact *big.Rat Simplex + Farkas certificate (LRA)
//	Tier B: Propositional CDCL SAT + independent RUP/model verification
//	Tier C: Exact multivariate polynomial equality normalization (PolyEq / Refl)
//	Tier D: Honest UNKNOWN (never silently passes)
func DischargeVC(vc VC) DischargeResult {
	if vc.Goal == nil {
		return unknownResult(vc)
	}

	// Trivial boolean constants.
	if b, ok := vc.Goal.(*PropBool); ok {
		if b.Val {
			ev, _ := json.Marshal(kernel.ReflEvidence{Expr: "true"})
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusProved,
					Rule:     kernel.RuleRefl,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Discharged: true,
			}
		}
		// Goal is literally false: if assumptions contradict via Tier A/B, it's vacuously proved!
		if r, ok := tryTierA(vc); ok {
			return r
		}
		if r, ok := tryTierB(vc); ok {
			return r
		}
		if len(vc.Assumptions) > 0 || vc.Weakened {
			return unknownResult(vc)
		}
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:     vc.ID,
				Span:   vc.Span,
				Status: kernel.StatusRefuted,
				Rule:   kernel.RuleRefl,
				Goal:   goalLabel(vc),
			},
			Counterexample: map[string]string{},
			Refuted:        true,
		}
	}

	// Respect explicit strategy hints first, then fall through carefully.
	switch vc.Strategy {
	case "poly", "eq":
		if r, ok := tryTierC(vc); ok {
			return r
		}
	case "farkas":
		if r, ok := tryTierA(vc); ok {
			return r
		}
	case "sat", "rup":
		if r, ok := tryTierB(vc); ok {
			return r
		}
	}

	// Fast syntactic reflexivity check (a == a).
	if cmp, ok := vc.Goal.(*PropCmp); ok && cmp.Op == "==" && cmp.LHS.String() == cmp.RHS.String() {
		ev, _ := json.Marshal(kernel.ReflEvidence{Expr: cmp.LHS.String()})
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:       vc.ID,
				Span:     vc.Span,
				Status:   kernel.StatusProved,
				Rule:     kernel.RuleRefl,
				Goal:     goalLabel(vc),
				Evidence: ev,
			},
			Discharged: true,
		}
	}

	// Tier A: Exact *big.Rat Simplex + Farkas certificate.
	if r, ok := tryTierA(vc); ok {
		return r
	}

	// Tier B: Propositional CDCL + isolated RUP verification.
	if r, ok := tryTierB(vc); ok {
		return r
	}

	// Tier C: Multivariate polynomial equality normalization over Q.
	if r, ok := tryTierC(vc); ok {
		return r
	}

	// Tier D: Honest UNKNOWN.
	return unknownResult(vc)
}

func goalLabel(vc VC) string {
	if vc.GoalText != "" {
		return vc.GoalText
	}
	if vc.Goal != nil {
		return vc.Goal.String()
	}
	return ""
}

func unknownResult(vc VC) DischargeResult {
	return DischargeResult{
		Obligation: kernel.Obligation{
			ID:     vc.ID,
			Span:   vc.Span,
			Status: kernel.StatusUnknown,
			Rule:   kernel.RuleRuntimeCheck,
			Goal:   goalLabel(vc),
		},
		Unknown: true,
	}
}

// --- Tier A: Exact *big.Rat Simplex + Farkas ---

func tryTierA(vc VC) (DischargeResult, bool) {
	// Negate the goal and conjoin with assumptions.
	// If Γ ∧ ¬goal is a conjunction of linear inequalities (or splits into DNF branches
	// where every branch is infeasible), then Γ ⊢ goal is PROVED!
	// If ANY branch is feasible, its model is a counterexample refuting the goal.
	baseBranches := [][]LinConstraint{{}}
	weakened := vc.Weakened
	for _, a := range vc.Assumptions {
		cs, ok := propToLinConstraintsWithInts(a, vc.IntVars)
		if ok {
			for i := range baseBranches {
				baseBranches[i] = append(baseBranches[i], cs...)
			}
			continue
		}
		// Bounded proof-by-cases for conditional linear assumptions (e.g. idiv integer corollaries).
		if disj, ok := propDisjToLinDNF(a, vc.IntVars); ok && len(disj) > 0 && len(baseBranches)*len(disj) <= 16 {
			next := make([][]LinConstraint, 0, len(baseBranches)*len(disj))
			for _, bb := range baseBranches {
				for _, d := range disj {
					merged := make([]LinConstraint, 0, len(bb)+len(d))
					merged = append(merged, bb...)
					merged = append(merged, d...)
					next = append(next, merged)
				}
			}
			baseBranches = next
			continue
		}
		// Skip non-linear assumption safely for PROVED (weakening Γ preserves validity),
		// but mark weakened so we never falsely emit REFUTED from a dropped hypothesis.
		weakened = true
	}

	negGoals, ok := negatePropToLinDNFWithInts(vc.Goal, vc.IntVars)
	if !ok || len(negGoals) == 0 {
		return DischargeResult{}, false
	}

	var negBranches [][]LinConstraint
	if len(baseBranches) == 1 && len(negGoals) == 1 {
		combined := make([]LinConstraint, 0, len(baseBranches[0])+len(negGoals[0]))
		combined = append(combined, baseBranches[0]...)
		combined = append(combined, negGoals[0]...)
		negBranches = [][]LinConstraint{combined}
	} else {
		for _, bb := range baseBranches {
			for _, ng := range negGoals {
				combined := make([]LinConstraint, 0, len(bb)+len(ng))
				combined = append(combined, bb...)
				combined = append(combined, ng...)
				negBranches = append(negBranches, combined)
			}
		}
	}

	// Require all branches to be infeasible to prove the VC.
	var firstFarkas *FarkasCert
	var subProofs []kernel.Obligation
	for bi, allRows := range negBranches {
		// Deduplicate variables in canonical order for kernel.LinArithEvidence.
		res := SolveLRA(allRows, 10000)
		if res.Err != nil {
			return DischargeResult{}, false
		}
		if res.Feasible {
			if weakened {
				// Cannot refute when hypotheses were dropped from Γ.
				return DischargeResult{}, false
			}
			model := res.Model
			if len(vc.IntVars) > 0 && !modelSatisfiesIntVars(model, vc.IntVars) {
				rounded, ok := tryRoundIntModel(model, allRows, vc.IntVars)
				if !ok {
					// LRA witness is fractional for an Int variable; do not falsely refute.
					return DischargeResult{}, false
				}
				model = rounded
			}
			ce := make(map[string]string, len(model))
			varNames := sortedMapKeys(model)
			witness := make([]string, len(varNames))
			for i, v := range varNames {
				s := model[v].RatString()
				ce[v] = s
				witness[i] = s
			}
			ev := encodeLinArithEvidence(allRows, nil, witness, varNames)
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusRefuted,
					Rule:     kernel.RuleLinArith,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Counterexample: ce,
				Refuted:        true,
			}, true
		}

		// Infeasible branch: record Farkas evidence.
		if bi == 0 {
			firstFarkas = res.Farkas
		}
		if len(negBranches) > 1 {
			varNames := collectLinVars(allRows)
			subEv := encodeLinArithEvidence(allRows, res.Farkas, nil, varNames)
			subProofs = append(subProofs, kernel.Obligation{
				ID:       vc.ID,
				Span:     vc.Span,
				Status:   kernel.StatusProved,
				Rule:     kernel.RuleLinArith,
				Goal:     goalLabel(vc),
				Evidence: subEv,
			})
		}
	}

	if len(negBranches) == 1 && firstFarkas != nil {
		allRows := firstFarkas.Rows
		varNames := collectLinVars(allRows)
		ev := encodeLinArithEvidence(allRows, firstFarkas, nil, varNames)
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:       vc.ID,
				Span:     vc.Span,
				Status:   kernel.StatusProved,
				Rule:     kernel.RuleLinArith,
				Goal:     goalLabel(vc),
				Evidence: ev,
			},
			Discharged: true,
		}, true
	}

	// Multiple branches (e.g. negating `==` gave `<` and `>`): emit first proof with sub-proofs.
	if len(subProofs) > 0 {
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:        vc.ID,
				Span:      vc.Span,
				Status:    kernel.StatusProved,
				Rule:      kernel.RuleLinArith,
				Goal:      goalLabel(vc),
				Evidence:  subProofs[0].Evidence,
				SubProofs: subProofs,
			},
			Discharged: true,
		}, true
	}

	return DischargeResult{}, false
}

func propToLinConstraints(p PropExpr) ([]LinConstraint, bool) {
	return propToLinConstraintsWithInts(p, nil)
}

func isIntLinVar(name string, intVars map[string]bool) bool {
	if strings.HasPrefix(name, "len(") && strings.HasSuffix(name, ")") {
		return true
	}
	return intVars[name]
}

// tightenIntStrictRow converts strict integer inequality (sum c_i x_i < rhs) with
// all-integer variables, coefficients, and RHS into equivalent (sum c_i x_i <= rhs - 1).
func tightenIntStrictRow(c LinConstraint, intVars map[string]bool) LinConstraint {
	if !c.Strict || len(intVars) == 0 && len(c.Coeffs) == 0 {
		return c
	}
	if c.RHS == nil || !c.RHS.IsInt() {
		return c
	}
	for v, coef := range c.Coeffs {
		if coef == nil || !coef.IsInt() || !isIntLinVar(v, intVars) {
			return c
		}
	}
	if len(c.Coeffs) == 0 {
		return c
	}
	return LinConstraint{
		Coeffs: c.Coeffs,
		RHS:    new(big.Rat).Sub(c.RHS, big.NewRat(1, 1)),
		Strict: false,
	}
}

func propToLinConstraintsWithInts(p PropExpr, intVars map[string]bool) ([]LinConstraint, bool) {
	switch t := p.(type) {
	case *PropBool:
		if t.Val {
			return nil, true
		}
		// false <=> 0 <= -1
		return []LinConstraint{{Coeffs: map[string]*big.Rat{}, RHS: big.NewRat(-1, 1)}}, true
	case *PropAnd:
		a, ok1 := propToLinConstraintsWithInts(t.A, intVars)
		b, ok2 := propToLinConstraintsWithInts(t.B, intVars)
		if !ok1 || !ok2 {
			return nil, false
		}
		return append(a, b...), true
	case *PropNot:
		branches, ok := negatePropToLinDNFWithInts(t.X, intVars)
		if !ok || len(branches) != 1 {
			return nil, false
		}
		return branches[0], true
	case *PropCmp:
		lc, lk, ok1 := arithToLin(t.LHS)
		rc, rk, ok2 := arithToLin(t.RHS)
		if !ok1 || !ok2 {
			return nil, false
		}
		// diff = LHS - RHS = sum coeffs*x + offset
		coeffs := make(map[string]*big.Rat)
		for v, r := range lc {
			coeffs[v] = new(big.Rat).Set(r)
		}
		for v, r := range rc {
			if cur, ok := coeffs[v]; ok {
				cur.Sub(cur, r)
				if cur.Sign() == 0 {
					delete(coeffs, v)
				}
			} else {
				coeffs[v] = new(big.Rat).Neg(r)
			}
		}
		offset := new(big.Rat).Sub(lk, rk)
		// diff OP 0  <=>  sum coeffs*x OP -offset
		rhs := new(big.Rat).Neg(offset)
		switch t.Op {
		case "<=":
			return []LinConstraint{{Coeffs: coeffs, RHS: rhs, Strict: false}}, true
		case "<":
			return []LinConstraint{tightenIntStrictRow(LinConstraint{Coeffs: coeffs, RHS: rhs, Strict: true}, intVars)}, true
		case ">=":
			return []LinConstraint{{Coeffs: negCoeffs(coeffs), RHS: new(big.Rat).Neg(rhs), Strict: false}}, true
		case ">":
			return []LinConstraint{tightenIntStrictRow(LinConstraint{Coeffs: negCoeffs(coeffs), RHS: new(big.Rat).Neg(rhs), Strict: true}, intVars)}, true
		case "==":
			return []LinConstraint{
				{Coeffs: coeffs, RHS: rhs, Strict: false},
				{Coeffs: negCoeffs(coeffs), RHS: new(big.Rat).Neg(rhs), Strict: false},
			}, true
		}
	}
	return nil, false
}

// propDisjToLinDNF splits a disjunctive/implication assumption (e.g. A => B or A || B)
// into a list of linear conjunctions for sound proof-by-cases in tryTierA.
func propDisjToLinDNF(p PropExpr, intVars map[string]bool) ([][]LinConstraint, bool) {
	switch t := p.(type) {
	case *PropOr:
		da, ok1 := propDisjToLinDNF(t.A, intVars)
		db, ok2 := propDisjToLinDNF(t.B, intVars)
		if !ok1 || !ok2 {
			return nil, false
		}
		return append(da, db...), true
	case *PropImplies:
		na, ok1 := negatePropToLinDNFWithInts(t.A, intVars)
		db, ok2 := propDisjToLinDNF(t.B, intVars)
		if !ok1 || !ok2 {
			return nil, false
		}
		return append(na, db...), true
	default:
		cs, ok := propToLinConstraintsWithInts(p, intVars)
		if !ok {
			return nil, false
		}
		return [][]LinConstraint{cs}, true
	}
}

// negatePropToLinDNF returns a disjunction of linear conjunctions representing ¬p.
func negatePropToLinDNF(p PropExpr) ([][]LinConstraint, bool) {
	return negatePropToLinDNFWithInts(p, nil)
}

func negatePropToLinDNFWithInts(p PropExpr, intVars map[string]bool) ([][]LinConstraint, bool) {
	switch t := p.(type) {
	case *PropBool:
		if t.Val {
			// ¬true == false <=> 0 <= -1
			return [][]LinConstraint{{{Coeffs: map[string]*big.Rat{}, RHS: big.NewRat(-1, 1)}}}, true
		}
		// ¬false == true (no constraints)
		return [][]LinConstraint{{}}, true
	case *PropNot:
		cs, ok := propToLinConstraintsWithInts(t.X, intVars)
		if !ok {
			return nil, false
		}
		return [][]LinConstraint{cs}, true
	case *PropOr:
		// ¬(A || B) = ¬A && ¬B
		da, ok1 := negatePropToLinDNFWithInts(t.A, intVars)
		db, ok2 := negatePropToLinDNFWithInts(t.B, intVars)
		if !ok1 || !ok2 {
			return nil, false
		}
		var out [][]LinConstraint
		for _, ba := range da {
			for _, bb := range db {
				merged := make([]LinConstraint, 0, len(ba)+len(bb))
				merged = append(merged, ba...)
				merged = append(merged, bb...)
				out = append(out, merged)
			}
		}
		return out, true
	case *PropAnd:
		// ¬(A && B) = ¬A || ¬B
		da, ok1 := negatePropToLinDNFWithInts(t.A, intVars)
		db, ok2 := negatePropToLinDNFWithInts(t.B, intVars)
		if !ok1 || !ok2 {
			return nil, false
		}
		return append(da, db...), true
	case *PropCmp:
		// Negate comparison operator directly.
		var negOp string
		switch t.Op {
		case "<":
			negOp = ">="
		case "<=":
			negOp = ">"
		case ">":
			negOp = "<="
		case ">=":
			negOp = "<"
		case "==":
			// ¬(LHS == RHS) <=> LHS < RHS || LHS > RHS
			lt, ok1 := propToLinConstraintsWithInts(&PropCmp{Op: "<", LHS: t.LHS, RHS: t.RHS}, intVars)
			gt, ok2 := propToLinConstraintsWithInts(&PropCmp{Op: ">", LHS: t.LHS, RHS: t.RHS}, intVars)
			if !ok1 || !ok2 {
				return nil, false
			}
			return [][]LinConstraint{lt, gt}, true
		case "!=":
			// ¬(LHS != RHS) <=> LHS == RHS
			eq, ok := propToLinConstraintsWithInts(&PropCmp{Op: "==", LHS: t.LHS, RHS: t.RHS}, intVars)
			if !ok {
				return nil, false
			}
			return [][]LinConstraint{eq}, true
		default:
			return nil, false
		}
		cs, ok := propToLinConstraintsWithInts(&PropCmp{Op: negOp, LHS: t.LHS, RHS: t.RHS}, intVars)
		if !ok {
			return nil, false
		}
		return [][]LinConstraint{cs}, true
	}
	return nil, false
}

func negCoeffs(m map[string]*big.Rat) map[string]*big.Rat {
	out := make(map[string]*big.Rat, len(m))
	for k, v := range m {
		out[k] = new(big.Rat).Neg(v)
	}
	return out
}

func collectLinVars(rows []LinConstraint) []string {
	set := make(map[string]bool)
	for _, r := range rows {
		for v, c := range r.Coeffs {
			if c != nil && c.Sign() != 0 {
				set[v] = true
			}
		}
	}
	vars := make([]string, 0, len(set))
	for v := range set {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return vars
}

func encodeLinArithEvidence(rows []LinConstraint, fc *FarkasCert, witness []string, varNames []string) json.RawMessage {
	A := make([][]string, len(rows))
	B := make([]string, len(rows))
	strict := make([]bool, len(rows))
	anyStrict := false

	for i, r := range rows {
		aRow := make([]string, len(varNames))
		for j, v := range varNames {
			if c, ok := r.Coeffs[v]; ok && c != nil {
				aRow[j] = c.RatString()
			} else {
				aRow[j] = "0"
			}
		}
		A[i] = aRow
		B[i] = ratCopy(r.RHS).RatString()
		strict[i] = r.Strict
		if r.Strict {
			anyStrict = true
		}
	}

	ev := kernel.LinArithEvidence{
		A:       A,
		B:       B,
		Witness: witness,
	}
	if anyStrict {
		ev.Strict = strict
	}
	if fc != nil {
		fy := make([]string, len(fc.Weights))
		for i, w := range fc.Weights {
			fy[i] = ratCopy(w).RatString()
		}
		ev.FarkasY = fy
	}
	raw, _ := json.Marshal(ev)
	return raw
}

// --- Tier B: Propositional CDCL + isolated RUP verification ---

type tseitinBuilder struct {
	numVars int
	varMap  map[string]int
	clauses []rup.Clause
}

func newTseitinBuilder() *tseitinBuilder {
	return &tseitinBuilder{
		varMap: make(map[string]int),
	}
}

func (tb *tseitinBuilder) newVar() int {
	v := tb.numVars
	tb.numVars++
	return v
}

func (tb *tseitinBuilder) namedVar(name string) int {
	if v, ok := tb.varMap[name]; ok {
		return v
	}
	v := tb.newVar()
	tb.varMap[name] = v
	return v
}

func (tb *tseitinBuilder) encode(p PropExpr) (int32, bool) {
	switch t := p.(type) {
	case *PropBool:
		v := tb.newVar()
		if t.Val {
			tb.clauses = append(tb.clauses, rup.Clause{rup.Lit(v, false)})
			return rup.Lit(v, false), true
		}
		tb.clauses = append(tb.clauses, rup.Clause{rup.Lit(v, true)})
		return rup.Lit(v, false), true
	case *PropVar:
		return rup.Lit(tb.namedVar(t.Name), false), true
	case *PropNot:
		x, ok := tb.encode(t.X)
		if !ok {
			return 0, false
		}
		return rup.Neg(x), true
	case *PropAnd:
		a, ok1 := tb.encode(t.A)
		b, ok2 := tb.encode(t.B)
		if !ok1 || !ok2 {
			return 0, false
		}
		out := rup.Lit(tb.newVar(), false)
		// out <=> (a && b): (~out|a), (~out|b), (out|~a|~b)
		tb.clauses = append(tb.clauses,
			rup.Clause{rup.Neg(out), a},
			rup.Clause{rup.Neg(out), b},
			rup.Clause{out, rup.Neg(a), rup.Neg(b)},
		)
		return out, true
	case *PropOr:
		a, ok1 := tb.encode(t.A)
		b, ok2 := tb.encode(t.B)
		if !ok1 || !ok2 {
			return 0, false
		}
		out := rup.Lit(tb.newVar(), false)
		// out <=> (a || b): (~a|out), (~b|out), (~out|a|b)
		tb.clauses = append(tb.clauses,
			rup.Clause{rup.Neg(a), out},
			rup.Clause{rup.Neg(b), out},
			rup.Clause{rup.Neg(out), a, b},
		)
		return out, true
	case *PropImplies:
		return tb.encode(&PropOr{A: &PropNot{X: t.A}, B: t.B})
	case *PropIff:
		a, ok1 := tb.encode(t.A)
		b, ok2 := tb.encode(t.B)
		if !ok1 || !ok2 {
			return 0, false
		}
		out := rup.Lit(tb.newVar(), false)
		// out <=> (a <=> b)
		tb.clauses = append(tb.clauses,
			rup.Clause{rup.Neg(out), rup.Neg(a), b},
			rup.Clause{rup.Neg(out), a, rup.Neg(b)},
			rup.Clause{out, a, b},
			rup.Clause{out, rup.Neg(a), rup.Neg(b)},
		)
		return out, true
	default:
		return 0, false
	}
}

func tryTierB(vc VC) (DischargeResult, bool) {
	tb := newTseitinBuilder()
	// Check if goal is purely propositional.
	goalLit, ok := tb.encode(vc.Goal)
	if !ok {
		return DischargeResult{}, false
	}
	// Encode any propositional assumptions.
	weakened := vc.Weakened
	for _, a := range vc.Assumptions {
		al, aok := tb.encode(a)
		if !aok {
			weakened = true
			continue // weakening Γ preserves UNSAT/PROVED soundness only
		}
		tb.clauses = append(tb.clauses, rup.Clause{al})
	}
	// Assert ¬goal.
	tb.clauses = append(tb.clauses, rup.Clause{rup.Neg(goalLit)})

	cnf := sat.CNF{
		NumVars: tb.numVars,
		Clauses: tb.clauses,
	}
	res := sat.Solve(cnf, true)
	switch res.Status {
	case "UNSAT":
		if err := rup.VerifyUNSAT(cnf.NumVars, cnf.Clauses, res.RUPTrace); err != nil {
			// Never trust an unverified solver claim!
			return DischargeResult{}, false
		}
		ev, _ := json.Marshal(kernel.SatUnsatRupEvidence{
			NumVars: cnf.NumVars,
			Clauses: cnf.Clauses,
			Trace:   res.RUPTrace,
		})
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:       vc.ID,
				Span:     vc.Span,
				Status:   kernel.StatusProved,
				Rule:     kernel.RuleSatUnsatRup,
				Goal:     goalLabel(vc),
				Evidence: ev,
			},
			Discharged: true,
		}, true
	case "SAT":
		if weakened {
			// Cannot refute when non-propositional hypotheses were dropped from Γ.
			return DischargeResult{}, false
		}
		if err := rup.VerifyModel(cnf.NumVars, cnf.Clauses, res.Model); err != nil {
			return DischargeResult{}, false
		}
		ce := make(map[string]string, len(tb.varMap))
		for name, v := range tb.varMap {
			if v < len(res.Model) {
				if res.Model[v] {
					ce[name] = "true"
				} else {
					ce[name] = "false"
				}
			}
		}
		ev, _ := json.Marshal(kernel.SatModelEvidence{
			NumVars: cnf.NumVars,
			Clauses: cnf.Clauses,
			Model:   res.Model,
		})
		return DischargeResult{
			Obligation: kernel.Obligation{
				ID:       vc.ID,
				Span:     vc.Span,
				Status:   kernel.StatusRefuted,
				Rule:     kernel.RuleSatModel,
				Goal:     goalLabel(vc),
				Evidence: ev,
			},
			Counterexample: ce,
			Refuted:        true,
		}, true
	default:
		return DischargeResult{}, false
	}
}

// --- Tier C: Exact multivariate polynomial equality over Q ---

func tryTierC(vc VC) (DischargeResult, bool) {
	cmp, ok := vc.Goal.(*PropCmp)
	if !ok || (cmp.Op != "==" && cmp.Op != "!=") {
		return DischargeResult{}, false
	}

	// Collect simple variable equality substitutions from assumptions (Γ).
	subst := make(map[string]*polyQ)
	for _, a := range vc.Assumptions {
		ac, ok := a.(*PropCmp)
		if !ok || ac.Op != "==" {
			continue
		}
		if lv, ok := ac.LHS.(*ArithVar); ok {
			if rp, ok := arithToPolyQ(ac.RHS, subst); ok {
				if !polyMentionsVar(rp, lv.Name) {
					subst[lv.Name] = rp
				}
			}
		} else if rv, ok := ac.RHS.(*ArithVar); ok {
			if lp, ok := arithToPolyQ(ac.LHS, subst); ok {
				if !polyMentionsVar(lp, rv.Name) {
					subst[rv.Name] = lp
				}
			}
		}
	}

	lp, ok1 := arithToPolyQ(cmp.LHS, subst)
	rp, ok2 := arithToPolyQ(cmp.RHS, subst)
	if !ok1 || !ok2 {
		return DischargeResult{}, false
	}
	diff := lp.sub(rp)
	ev, _ := json.Marshal(kernel.PolyEqEvidence{
		LHS: cmp.LHS.String(),
		RHS: cmp.RHS.String(),
	})

	if cmp.Op == "==" {
		if diff.isZero() {
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusProved,
					Rule:     kernel.RulePolyEq,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Discharged: true,
			}, true
		}
		if c, isC := diff.isConst(); isC && c.Sign() != 0 && len(vc.Assumptions) == 0 {
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusRefuted,
					Rule:     kernel.RulePolyEq,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Counterexample: map[string]string{"diff": c.RatString()},
				Refuted:        true,
			}, true
		}
	} else { // "!="
		if c, isC := diff.isConst(); isC && c.Sign() != 0 {
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusProved,
					Rule:     kernel.RulePolyEq,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Discharged: true,
			}, true
		}
		if diff.isZero() && len(vc.Assumptions) == 0 {
			return DischargeResult{
				Obligation: kernel.Obligation{
					ID:       vc.ID,
					Span:     vc.Span,
					Status:   kernel.StatusRefuted,
					Rule:     kernel.RulePolyEq,
					Goal:     goalLabel(vc),
					Evidence: ev,
				},
				Counterexample: map[string]string{"diff": "0"},
				Refuted:        true,
			}, true
		}
	}

	return DischargeResult{}, false
}

func modelSatisfiesIntVars(model map[string]*big.Rat, intVars map[string]bool) bool {
	for v, r := range model {
		if intVars[v] && (r == nil || !r.IsInt()) {
			return false
		}
	}
	return true
}

func satisfiesLinRows(model map[string]*big.Rat, rows []LinConstraint) bool {
	for _, row := range rows {
		sum := new(big.Rat)
		for v, c := range row.Coeffs {
			if mv, ok := model[v]; ok && mv != nil && c != nil {
				sum.Add(sum, new(big.Rat).Mul(c, mv))
			}
		}
		cmp := sum.Cmp(row.RHS)
		if row.Strict {
			if cmp >= 0 {
				return false
			}
		} else {
			if cmp > 0 {
				return false
			}
		}
	}
	return true
}

func floorRatInt(r *big.Rat) *big.Rat {
	q := new(big.Int)
	rem := new(big.Int)
	q.QuoRem(r.Num(), r.Denom(), rem)
	if rem.Sign() < 0 {
		q.Sub(q, big.NewInt(1))
	}
	return new(big.Rat).SetInt(q)
}

func ceilRatInt(r *big.Rat) *big.Rat {
	q := new(big.Int)
	rem := new(big.Int)
	q.QuoRem(r.Num(), r.Denom(), rem)
	if rem.Sign() > 0 {
		q.Add(q, big.NewInt(1))
	}
	return new(big.Rat).SetInt(q)
}

// tryRoundIntModel tries rounding fractional Int variables (up to 6 vars) to nearby
// integers and checks exact feasibility against all linear rows.
func tryRoundIntModel(model map[string]*big.Rat, rows []LinConstraint, intVars map[string]bool) (map[string]*big.Rat, bool) {
	var fracVars []string
	for v, r := range model {
		if intVars[v] && r != nil && !r.IsInt() {
			fracVars = append(fracVars, v)
		}
	}
	if len(fracVars) == 0 {
		return model, true
	}
	if len(fracVars) > 6 {
		return nil, false
	}
	sort.Strings(fracVars)
	cand := make(map[string]*big.Rat, len(model))
	for k, v := range model {
		cand[k] = ratCopy(v)
	}
	var search func(idx int) bool
	search = func(idx int) bool {
		if idx == len(fracVars) {
			return satisfiesLinRows(cand, rows)
		}
		v := fracVars[idx]
		orig := model[v]
		cand[v] = floorRatInt(orig)
		if search(idx + 1) {
			return true
		}
		cand[v] = ceilRatInt(orig)
		return search(idx + 1)
	}
	if search(0) {
		return cand, true
	}
	return nil, false
}

func polyMentionsVar(p *polyQ, name string) bool {
	for mono := range p.terms {
		m := parseMonomial(mono)
		if m[name] > 0 {
			return true
		}
	}
	return false
}

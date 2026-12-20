package types

import (
	"math/big"

	"noether/internal/smt"
)

// ProveSortedArrayQuery checks whether a ground sorted-array property holds using
// internal/smt's EUF + LRA/LIA + ground E-matching solver:
//
//	sorted(arr) && premises => goal
//
// where premises and goal compare array accesses a[i] and linear index expressions.
// Returns true iff the SMT solver proves the negated query UNSAT.
func ProveSortedArrayQuery(arrName string, intVars []string, idxExprs []smt.LinearExpr,
	extra func(s *smt.Solver, arr smt.TermID, selVars []string)) smt.Result {
	s := smt.NewSolver()
	for _, iv := range intVars {
		s.DeclareInt(iv)
	}
	arr := s.Term(arrName)
	s.AssertSorted(arr)
	selVars := make([]string, len(idxExprs))
	for i, ie := range idxExprs {
		idxTerm := s.Term(arrName + "_idx_" + string(rune('0'+i)))
		_, sv := s.SelectTerm(arr, idxTerm, ie)
		selVars[i] = sv
	}
	if extra != nil {
		extra(s, arr, selVars)
	}
	return s.Solve(true)
}

// propToSMTCond lowers a simple linear PropCmp or conjunction into SMT constraints
// when possible. Used by tryTierSMT to discharge pure linear/integer/sorted-array VCs.
func addLinearPropToSMT(s *smt.Solver, p PropExpr, assertTrue bool) bool {
	if p == nil {
		return false
	}
	switch t := p.(type) {
	case *PropBool:
		if t.Val == assertTrue {
			return true
		}
		v := s.NewBoolVar()
		s.AddClause(v)
		s.AddClause(v ^ 1)
		return true
	case *PropAnd:
		if assertTrue {
			return addLinearPropToSMT(s, t.A, true) && addLinearPropToSMT(s, t.B, true)
		}
		// !(A && B) <=> !A || !B
		la, ok1 := encodeLinearPropLit(s, t.A)
		lb, ok2 := encodeLinearPropLit(s, t.B)
		if !ok1 || !ok2 {
			return false
		}
		s.AddClause(la^1, lb^1)
		return true
	case *PropOr:
		if !assertTrue {
			return addLinearPropToSMT(s, t.A, false) && addLinearPropToSMT(s, t.B, false)
		}
		la, ok1 := encodeLinearPropLit(s, t.A)
		lb, ok2 := encodeLinearPropLit(s, t.B)
		if !ok1 || !ok2 {
			return false
		}
		s.AddClause(la, lb)
		return true
	case *PropNot:
		return addLinearPropToSMT(s, t.X, !assertTrue)
	case *PropImplies:
		return addLinearPropToSMT(s, &PropOr{A: &PropNot{X: t.A}, B: t.B}, assertTrue)
	case *PropCmp:
		lit, ok := encodeLinearPropLit(s, t)
		if !ok {
			return false
		}
		if !assertTrue {
			lit ^= 1
		}
		s.AddClause(lit)
		return true
	default:
		return false
	}
}

func encodeLinearPropLit(s *smt.Solver, p PropExpr) (int32, bool) {
	cmp, ok := p.(*PropCmp)
	if !ok {
		return 0, false
	}
	lc, lk, ok1 := arithToLin(cmp.LHS)
	rc, rk, ok2 := arithToLin(cmp.RHS)
	if !ok1 || !ok2 {
		return 0, false
	}
	coeffs := make(smt.LinearExpr)
	for v, r := range lc {
		coeffs[v] = new(big.Rat).Set(r)
	}
	for v, r := range rc {
		if cur, exists := coeffs[v]; exists {
			cur.Sub(cur, r)
			if cur.Sign() == 0 {
				delete(coeffs, v)
			}
		} else {
			coeffs[v] = new(big.Rat).Neg(r)
		}
	}
	rhs := new(big.Rat).Sub(rk, lk)
	var op smt.CmpOp
	switch cmp.Op {
	case "<=":
		op = smt.OpLE
	case "<":
		op = smt.OpLT
	case ">=":
		op = smt.OpGE
	case ">":
		op = smt.OpGT
	case "==":
		op = smt.OpEQ
	case "!=":
		return s.Arith(smt.LinearConstraint{Coeffs: coeffs, Op: smt.OpEQ, RHS: rhs}) ^ 1, true
	default:
		return 0, false
	}
	return s.Arith(smt.LinearConstraint{Coeffs: coeffs, Op: op, RHS: rhs}), true
}

// isSortedCall checks whether text/expr represents sorted(arrName).
func isSortedOpaque(p PropExpr) (string, bool) {
	op, ok := p.(*PropOpaque)
	if !ok {
		return "", false
	}
	s := op.Text
	if len(s) > 8 && s[:7] == "sorted(" && s[len(s)-1] == ')' {
		return s[7 : len(s)-1], true
	}
	return "", false
}

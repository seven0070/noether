package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// SynthesizeGCDDescentProof synthesizes a zero-AI, zero-Mathlib, pure core
// Lean 4 tactic proof body (without leading `by`) for three general families:
//   - Engine 1: General affine linear Bézout / Euclidean GCD (`Nat.gcd (a*n+b) (c*n+d) = g`),
//     generalized prime-modulus affine GCD, nonlinear coprime shift (`Nat.gcd (Q*b+1) b = 1`),
//     and 2-variable unimodular / polynomial-shift GCD equalities.
//   - Engine 2: General homogeneous GCD-power divisibility
//     (`(Nat.gcd a b)^k ∣ P(a, b)` or `Nat.gcd a b * ... * Nat.gcd a b ∣ P(a, b)`).
//   - Engine 3: General prime k-th root irrationality / infinite descent
//     (`NoetherPrime p → a ^ k = p ^ r * b ^ k → a = 0 ∧ b = 0` for `k ≥ 2, 1 ≤ r < k`,
//     plus expanded/reordered/contrapositive and concrete prime-factor forms).
//
// Every synthesized proof is self-contained (requiring only `NoetherPrime` via
// `EnsureCoreDefsFor` when referenced in the statement) and is independently
// kernel-verified by Lean 4 + `#print axioms`.
func SynthesizeGCDDescentProof(stmt string) (string, bool) {
	if body, ok := synthAffineBezoutGCD(stmt); ok {
		return body, true
	}
	if body, ok := synthHomogeneousGCDPower(stmt); ok {
		return body, true
	}
	if body, ok := synthPrimeRootDescent(stmt); ok {
		return body, true
	}
	if body, ok := synthCoprimeInvariance(stmt); ok {
		return body, true
	}
	if body, ok := synthGCDFactorBound(stmt); ok {
		return body, true
	}
	if body, ok := synthExponentAlignmentDiv(stmt); ok {
		return body, true
	}
	if body, ok := synthIntGCDIdealDvd(stmt); ok {
		return body, true
	}
	if body, ok := synthFermatAdjacentCoprime(stmt); ok {
		return body, true
	}
	if body, ok := synthSophieGermainQuartic(stmt); ok {
		return body, true
	}
	return "", false
}

// ============================================================================
// Shared Pure-Nat Polynomial & Rendering Helpers (stdlib only)
// ============================================================================

const gcdDescentMaxPow = 12

// gcdDescentArithToRatPoly converts a pure Nat polynomial AST node (only `+`,
// `*`, `^` with constant exponent <= maxExp, nonnegative integer literals, and
// variables in vars) into an exact ratPoly. If gcdVarName != "" and gcdX/gcdY
// are set, occurrences of `Nat.gcd gcdX gcdY` (or `Nat.gcd gcdY gcdX`, setting
// *swapped = true) are mapped to variable gcdVarName.
func gcdDescentArithToRatPoly(node arithNode, vars []string, gcdX, gcdY, gcdVarName string, swapped *bool, maxExp int) (*ratPoly, bool) {
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	var conv func(a arithNode) (*ratPoly, bool)
	conv = func(a arithNode) (*ratPoly, bool) {
		switch n := a.(type) {
		case intLit:
			if n.val.Sign() < 0 {
				return nil, false
			}
			return newRatPolyConst(vars, new(big.Rat).SetInt(n.val)), true
		case varRef:
			idx, ok := varIdx[n.name]
			if !ok {
				return nil, false
			}
			out := newRatPoly(vars)
			exps := make([]int, len(vars))
			exps[idx] = 1
			out.setExp(exps, big.NewRat(1, 1))
			return out, true
		case callArith:
			if gcdVarName == "" || n.fn != "Nat.gcd" || len(n.args) != 2 {
				return nil, false
			}
			vx, okX := n.args[0].(varRef)
			vy, okY := n.args[1].(varRef)
			if !okX || !okY {
				return nil, false
			}
			if vx.name == gcdX && vy.name == gcdY {
				idx := varIdx[gcdVarName]
				out := newRatPoly(vars)
				exps := make([]int, len(vars))
				exps[idx] = 1
				out.setExp(exps, big.NewRat(1, 1))
				return out, true
			}
			if gcdX != gcdY && vx.name == gcdY && vy.name == gcdX {
				if swapped != nil {
					*swapped = true
				}
				idx := varIdx[gcdVarName]
				out := newRatPoly(vars)
				exps := make([]int, len(vars))
				exps[idx] = 1
				out.setExp(exps, big.NewRat(1, 1))
				return out, true
			}
			return nil, false
		case binArith:
			switch n.op {
			case tokPlus:
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				return l.add(r), true
			case tokStar:
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				return l.mul(r), true
			case tokCaret:
				el, okE := n.right.(intLit)
				if !okE || !el.val.IsInt64() {
					return nil, false
				}
				exp := int(el.val.Int64())
				if exp < 0 || exp > maxExp {
					return nil, false
				}
				base, okB := conv(n.left)
				if !okB {
					return nil, false
				}
				res := newRatPolyConst(vars, big.NewRat(1, 1))
				for i := 0; i < exp; i++ {
					res = res.mul(base)
				}
				return res, true
			default:
				return nil, false
			}
		default:
			return nil, false
		}
	}
	return conv(node)
}

// gcdDescentRenderArith renders an arithNode (including Nat.gcd calls) back to
// valid Lean 4 Nat syntax with safe parenthesization.
func gcdDescentRenderArith(node arithNode) (string, bool) {
	switch n := node.(type) {
	case intLit:
		return n.val.String(), true
	case varRef:
		return n.name, true
	case binArith:
		l, okL := gcdDescentRenderArith(n.left)
		r, okR := gcdDescentRenderArith(n.right)
		if !okL || !okR {
			return "", false
		}
		switch n.op {
		case tokPlus:
			return fmt.Sprintf("(%s + %s)", l, r), true
		case tokStar:
			return fmt.Sprintf("(%s * %s)", l, r), true
		case tokCaret:
			return fmt.Sprintf("(%s ^ %s)", l, r), true
		default:
			return "", false
		}
	case callArith:
		if n.fn != "Nat.gcd" || len(n.args) != 2 {
			return "", false
		}
		a0, ok0 := gcdDescentRenderArith(n.args[0])
		a1, ok1 := gcdDescentRenderArith(n.args[1])
		if !ok0 || !ok1 {
			return "", false
		}
		return fmt.Sprintf("(Nat.gcd %s %s)", gcdDescentWrapAtom(a0), gcdDescentWrapAtom(a1)), true
	default:
		return "", false
	}
}

func gcdDescentWrapAtom(s string) string {
	if s == "" {
		return s
	}
	if strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") {
		// Verify matching outer parens.
		depth := 0
		matchedOuter := true
		for i := 0; i < len(s); i++ {
			if s[i] == '(' {
				depth++
			} else if s[i] == ')' {
				depth--
				if depth == 0 && i < len(s)-1 {
					matchedOuter = false
					break
				}
			}
		}
		if matchedOuter {
			return s
		}
	}
	if !strings.ContainsAny(s, " +-*/%^") {
		return s
	}
	return "(" + s + ")"
}

// gcdDescentRenderRatPoly renders a nonnegative integer ratPoly deterministically
// as a Lean 4 Nat expression.
func gcdDescentRenderRatPoly(p *ratPoly) (string, bool) {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "0", true
	}
	nv := len(p.vars)
	terms := make([]string, 0, len(keys))
	for _, k := range keys {
		c := p.terms[k]
		if !c.IsInt() || c.Sign() <= 0 {
			return "", false
		}
		coeff := new(big.Int).Set(c.Num())
		exps := parseMonoKey(k, nv)
		var factors []string
		for i, e := range exps {
			if e == 0 {
				continue
			}
			if e == 1 {
				factors = append(factors, p.vars[i])
			} else {
				factors = append(factors, fmt.Sprintf("%s ^ %d", p.vars[i], e))
			}
		}
		if len(factors) == 0 {
			terms = append(terms, coeff.String())
			continue
		}
		if coeff.Cmp(big.NewInt(1)) != 0 {
			factors = append([]string{coeff.String()}, factors...)
		}
		terms = append(terms, strings.Join(factors, " * "))
	}
	return strings.Join(terms, " + "), true
}

func gcdDescentPolyTotalDeg(p *ratPoly) int {
	maxDeg := 0
	nv := len(p.vars)
	for k := range p.terms {
		exps := parseMonoKey(k, nv)
		d := 0
		for _, e := range exps {
			d += e
		}
		if d > maxDeg {
			maxDeg = d
		}
	}
	return maxDeg
}

func gcdDescentPolyUsedVars(p *ratPoly) []int {
	nv := len(p.vars)
	used := make([]bool, nv)
	for k := range p.terms {
		exps := parseMonoKey(k, nv)
		for i, e := range exps {
			if e > 0 {
				used[i] = true
			}
		}
	}
	var out []int
	for i, u := range used {
		if u {
			out = append(out, i)
		}
	}
	return out
}

func gcdDescentPolyConst(p *ratPoly) (*big.Int, bool) {
	if gcdDescentPolyTotalDeg(p) != 0 {
		return nil, false
	}
	if len(p.terms) == 0 {
		return big.NewInt(0), true
	}
	c, ok := p.terms[monoKey(make([]int, len(p.vars)))]
	if !ok || !c.IsInt() || c.Sign() < 0 {
		return nil, false
	}
	return new(big.Int).Set(c.Num()), true
}

// gcdDescentExtractAffine1 extracts (slope, intercept) for a degree <= 1
// nonnegative-integer polynomial in at most a single variable vars[varIdx].
func gcdDescentExtractAffine1(p *ratPoly, varIdx int) (slope, intercept *big.Int, ok bool) {
	nv := len(p.vars)
	slope = big.NewInt(0)
	intercept = big.NewInt(0)
	for k, c := range p.terms {
		if !c.IsInt() || c.Sign() < 0 {
			return nil, nil, false
		}
		exps := parseMonoKey(k, nv)
		deg := 0
		for i, e := range exps {
			if e > 0 && i != varIdx {
				return nil, nil, false
			}
			deg += e
		}
		if deg == 0 {
			intercept.Add(intercept, c.Num())
		} else if deg == 1 {
			slope.Add(slope, c.Num())
		} else {
			return nil, nil, false
		}
	}
	return slope, intercept, true
}

// gcdDescentExtractHomogLinear2 extracts (c0, c1) for a homogeneous degree-1
// (or zero) nonnegative-integer polynomial in variables (vars[idx0], vars[idx1]).
func gcdDescentExtractHomogLinear2(p *ratPoly, idx0, idx1 int) (c0, c1 *big.Int, ok bool) {
	nv := len(p.vars)
	c0 = big.NewInt(0)
	c1 = big.NewInt(0)
	for k, c := range p.terms {
		if !c.IsInt() || c.Sign() < 0 {
			return nil, nil, false
		}
		exps := parseMonoKey(k, nv)
		deg := 0
		for i, e := range exps {
			if e > 0 && i != idx0 && i != idx1 {
				return nil, nil, false
			}
			deg += e
		}
		if deg != 1 {
			return nil, nil, false
		}
		if exps[idx0] == 1 {
			c0.Add(c0, c.Num())
		} else if exps[idx1] == 1 {
			c1.Add(c1, c.Num())
		} else {
			return nil, nil, false
		}
	}
	return c0, c1, true
}

func gcdDescentBigDivides(d, n *big.Int) bool {
	if d.Sign() == 0 {
		return n.Sign() == 0
	}
	rem := new(big.Int).Rem(n, d)
	return rem.Sign() == 0
}

func gcdDescentDistinctPrimesInt64(n int64) []int64 {
	var out []int64
	rem := n
	for d := int64(2); d*d <= rem; d++ {
		if rem%d == 0 {
			out = append(out, d)
			for rem%d == 0 {
				rem /= d
			}
		}
	}
	if rem > 1 {
		out = append(out, rem)
	}
	return out
}

// ============================================================================
// Engine 1: General Affine Linear Bézout / Euclidean GCD & Unimodular 2-Var GCD
// ============================================================================

func synthAffineBezoutGCD(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") || !strings.Contains(stmt, "=") {
		return "", false
	}
	if strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") ||
		strings.Contains(stmt, "∃") || strings.Contains(stmt, ": Int") {
		return "", false
	}

	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) > 6 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}
	cmp, ok := body.(cmpProp)
	if !ok || cmp.op != tokEq {
		return "", false
	}

	callL, okL := cmp.left.(callArith)
	callR, okR := cmp.right.(callArith)
	isGCDL := okL && callL.fn == "Nat.gcd" && len(callL.args) == 2
	isGCDR := okR && callR.fn == "Nat.gcd" && len(callR.args) == 2

	if isGCDL && !isGCDR {
		return synthAffineGCDConstTarget(order, callL, cmp.right, false)
	}
	if isGCDR && !isGCDL {
		return synthAffineGCDConstTarget(order, callR, cmp.left, true)
	}
	if isGCDL && isGCDR {
		return synthTwoVarGCDEquality(order, callL, callR)
	}
	return "", false
}

func synthAffineGCDConstTarget(order []string, gcdCall callArith, target arithNode, flipped bool) (string, bool) {
	pTarget, okT := gcdDescentArithToRatPoly(target, order, "", "", "", nil, gcdDescentMaxPow)
	if !okT {
		return "", false
	}
	gVal, okG := gcdDescentPolyConst(pTarget)
	if !okG {
		return "", false
	}

	pA, okA := gcdDescentArithToRatPoly(gcdCall.args[0], order, "", "", "", nil, gcdDescentMaxPow)
	pB, okB := gcdDescentArithToRatPoly(gcdCall.args[1], order, "", "", "", nil, gcdDescentMaxPow)
	if !okA || !okB {
		return "", false
	}

	strA, okSA := gcdDescentRenderArith(gcdCall.args[0])
	strB, okSB := gcdDescentRenderArith(gcdCall.args[1])
	if !okSA || !okSB {
		return "", false
	}
	atomA := gcdDescentWrapAtom(strA)
	atomB := gcdDescentWrapAtom(strB)
	gcdTerm := fmt.Sprintf("Nat.gcd %s %s", atomA, atomB)

	usedVarsA := gcdDescentPolyUsedVars(pA)
	usedVarsB := gcdDescentPolyUsedVars(pB)
	varSet := make(map[int]bool)
	for _, idx := range usedVarsA {
		varSet[idx] = true
	}
	for _, idx := range usedVarsB {
		varSet[idx] = true
	}

	// Subcase 1A-i: Affine in at most 1 variable (a*n + b, c*n + d) without `^`.
	if len(varSet) <= 1 && gcdDescentPolyTotalDeg(pA) <= 1 && gcdDescentPolyTotalDeg(pB) <= 1 &&
		!gcdDescentHasCaret(gcdCall.args[0]) && !gcdDescentHasCaret(gcdCall.args[1]) {
		varIdx := 0
		for idx := range varSet {
			varIdx = idx
		}
		var a, b, c, d *big.Int
		var vName string
		if len(order) == 0 {
			var ok1, ok2 bool
			a, c = big.NewInt(0), big.NewInt(0)
			b, ok1 = gcdDescentPolyConst(pA)
			d, ok2 = gcdDescentPolyConst(pB)
			if !ok1 || !ok2 {
				return "", false
			}
		} else {
			var ok1, ok2 bool
			a, b, ok1 = gcdDescentExtractAffine1(pA, varIdx)
			c, d, ok2 = gcdDescentExtractAffine1(pB, varIdx)
			if !ok1 || !ok2 {
				return "", false
			}
			vName = order[varIdx]
		}
		return emitAffineBezout1VarProof(order, vName, atomA, atomB, gcdTerm, a, b, c, d, gVal, flipped)
	}

	// Subcase 1A-ii: Nonlinear polynomial coprimality `Nat.gcd A B = 1` when
	// `A = Q * B + 1` or `B = Q * A + 1` with `B` (resp. `A`) a single variable.
	if gVal.Cmp(big.NewInt(1)) == 0 {
		if body, ok := tryEmitPolyShiftCoprime(order, gcdCall.args[0], gcdCall.args[1], pA, pB, atomA, atomB, gcdTerm, flipped); ok {
			return body, true
		}
	}
	return "", false
}

func gcdDescentHasCaret(node arithNode) bool {
	switch n := node.(type) {
	case binArith:
		if n.op == tokCaret {
			return true
		}
		return gcdDescentHasCaret(n.left) || gcdDescentHasCaret(n.right)
	case negArith:
		return gcdDescentHasCaret(n.sub)
	case callArith:
		for _, a := range n.args {
			if gcdDescentHasCaret(a) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func emitAffineBezout1VarProof(order []string, vName, atomA, atomB, gcdTerm string, a, b, c, d, g *big.Int, flipped bool) (string, bool) {
	used := make(map[string]bool, len(order)+20)
	for _, v := range order {
		used[v] = true
	}

	var sb strings.Builder
	if len(order) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	}
	if flipped {
		sb.WriteString("symm\n")
	}

	// Degenerate constant case: a == 0 && c == 0.
	if a.Sign() == 0 && c.Sign() == 0 {
		actual := new(big.Int).GCD(nil, nil, b, d)
		if actual.Cmp(g) != 0 {
			return "", false
		}
		var rws []string
		if atomA != b.String() {
			hA := freshLocalName("_hA", used)
			fmt.Fprintf(&sb, "have %s : %s = %s := by omega\n", hA, atomA, b.String())
			rws = append(rws, hA)
		}
		if atomB != d.String() {
			hB := freshLocalName("_hB", used)
			fmt.Fprintf(&sb, "have %s : %s = %s := by omega\n", hB, atomB, d.String())
			rws = append(rws, hB)
		}
		if len(rws) > 0 {
			fmt.Fprintf(&sb, "rw [%s]\n", strings.Join(rws, ", "))
		}
		sb.WriteString("decide")
		return sb.String(), true
	}

	// Non-constant affine case requires g >= 1 and g ∣ a, b, c, d.
	if g.Sign() <= 0 {
		return "", false
	}
	if !gcdDescentBigDivides(g, a) || !gcdDescentBigDivides(g, b) ||
		!gcdDescentBigDivides(g, c) || !gcdDescentBigDivides(g, d) {
		return "", false
	}

	k := new(big.Int).GCD(nil, nil, a, c)
	if k.Sign() <= 0 {
		return "", false
	}
	u := new(big.Int).Quo(c, k)
	v := new(big.Int).Quo(a, k)
	ub := new(big.Int).Mul(u, b)
	vd := new(big.Int).Mul(v, d)
	diff := new(big.Int).Sub(ub, vd)
	if diff.Sign() == 0 {
		return "", false // R = 0 => non-constant linear factor in n!
	}
	R := new(big.Int).Abs(diff)
	if !gcdDescentBigDivides(g, R) {
		return "", false
	}
	D := new(big.Int).Quo(R, g)

	// Emit Bézout divisibility: `gcdTerm ∣ R` without Nat subtraction.
	hl := freshLocalName("_hl", used)
	hr := freshLocalName("_hr", used)
	heq := freshLocalName("_heq", used)
	hshifted := freshLocalName("_hsh", used)
	hdR := freshLocalName("_hd", used)

	fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
		hl, gcdTerm, u.String(), atomA, atomA, atomB, atomA, u.String())
	fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
		hr, gcdTerm, v.String(), atomB, atomA, atomB, atomB, v.String())

	if diff.Sign() > 0 {
		// u * A = v * B + R
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n",
			heq, u.String(), atomA, v.String(), atomB, R.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n",
			hshifted, gcdTerm, v.String(), atomB, R.String(), gcdTerm, heq, hl)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n",
			hdR, gcdTerm, R.String(), hr, hshifted)
	} else {
		// v * B = u * A + R
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n",
			heq, v.String(), atomB, u.String(), atomA, R.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n",
			hshifted, gcdTerm, u.String(), atomA, R.String(), gcdTerm, heq, hr)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n",
			hdR, gcdTerm, R.String(), hl, hshifted)
	}

	// Primary exact 1-step Bézout case: D == 1 (R == g).
	if D.Cmp(big.NewInt(1)) == 0 {
		if g.Cmp(big.NewInt(1)) == 0 {
			fmt.Fprintf(&sb, "exact Nat.eq_one_of_dvd_one %s", hdR)
			return sb.String(), true
		}
		hg1 := freshLocalName("_hg1", used)
		hg2 := freshLocalName("_hg2", used)
		hgd := freshLocalName("_hgd", used)
		ag := new(big.Int).Quo(a, g)
		bg := new(big.Int).Quo(b, g)
		cg := new(big.Int).Quo(c, g)
		dg := new(big.Int).Quo(d, g)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := ⟨%s * %s + %s, by omega⟩\n", hg1, g.String(), atomA, ag.String(), vName, bg.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := ⟨%s * %s + %s, by omega⟩\n", hg2, g.String(), atomB, cg.String(), vName, dg.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hgd, g.String(), gcdTerm, hg1, hg2)
		fmt.Fprintf(&sb, "exact Nat.dvd_antisymm %s %s", hdR, hgd)
		return sb.String(), true
	}

	// Generalized case: D > 1 (e.g. gcd(6n+1, 6n+5) = 1, gcd(2n+1, 2) = 1, gcd(4n+2, 4n+6) = 2).
	if !D.IsInt64() || D.Int64() > 1024 {
		return "", false
	}
	dInt := D.Int64()
	primes := gcdDescentDistinctPrimesInt64(dInt)
	if len(primes) == 0 {
		return "", false
	}

	ag := new(big.Int).Quo(a, g)
	bg := new(big.Int).Quo(b, g)
	cg := new(big.Int).Quo(c, g)
	dg := new(big.Int).Quo(d, g)

	type primeElim struct {
		prime    int64
		fromLeft bool
	}
	elims := make([]primeElim, 0, len(primes))
	for _, pr := range primes {
		pb := big.NewInt(pr)
		if gcdDescentBigDivides(pb, ag) && !gcdDescentBigDivides(pb, bg) {
			elims = append(elims, primeElim{prime: pr, fromLeft: true})
		} else if gcdDescentBigDivides(pb, cg) && !gcdDescentBigDivides(pb, dg) {
			elims = append(elims, primeElim{prime: pr, fromLeft: false})
		} else {
			// Prime pr divides gcd(A(n)/g, B(n)/g) for some n => claim is FALSE!
			return "", false
		}
	}

	hgd := freshLocalName("_hgd", used)
	if g.Cmp(big.NewInt(1)) == 0 {
		fmt.Fprintf(&sb, "have %s : 1 ∣ %s := Nat.one_dvd _\n", hgd, gcdTerm)
	} else {
		hg1 := freshLocalName("_hg1", used)
		hg2 := freshLocalName("_hg2", used)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := ⟨%s * %s + %s, by omega⟩\n", hg1, g.String(), atomA, ag.String(), vName, bg.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := ⟨%s * %s + %s, by omega⟩\n", hg2, g.String(), atomB, cg.String(), vName, dg.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hgd, g.String(), gcdTerm, hg1, hg2)
	}

	tVar := freshLocalName("_t", used)
	ht := freshLocalName("_ht", used)
	htDvd := freshLocalName("_ht_dvd", used)
	qVar := freshLocalName("_q", used)
	hq := freshLocalName("_hq", used)
	hq2 := freshLocalName("_hq2", used)

	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := %s\n", tVar, ht, hgd)
	fmt.Fprintf(&sb, "have %s : %s ∣ %d := by\n", htDvd, tVar, dInt)
	fmt.Fprintf(&sb, "  rcases %s with ⟨%s, %s⟩\n", hdR, qVar, hq)
	fmt.Fprintf(&sb, "  rw [%s, Nat.mul_assoc] at %s\n", ht, hq)
	fmt.Fprintf(&sb, "  have %s : %s * %d = %s * (%s * %s) := (by decide : %s * %d = %s).trans %s\n",
		hq2, g.String(), dInt, g.String(), tVar, qVar, g.String(), dInt, R.String(), hq)
	fmt.Fprintf(&sb, "  exact ⟨%s, Nat.eq_of_mul_eq_mul_left (by decide : 0 < %s) %s⟩\n", qVar, g.String(), hq2)

	hnpNames := make([]string, 0, len(elims))
	var finHyps strings.Builder
	kFin := freshLocalName("_k", used)
	for i, el := range elims {
		hnp := freshLocalName(fmt.Sprintf("_hnp%d", i), used)
		hm := freshLocalName("_hm", used)
		hpt := freshLocalName("_hpt", used)
		hdgp := freshLocalName("_hdgp", used)
		sVar := freshLocalName("_s", used)
		hs := freshLocalName("_hs", used)
		hnpNames = append(hnpNames, hnp)
		fmt.Fprintf(&finHyps, "%s.val %% %d ≠ 0 → ", kFin, el.prime)

		fmt.Fprintf(&sb, "have %s : %s %% %d ≠ 0 := by\n", hnp, tVar, el.prime)
		fmt.Fprintf(&sb, "  intro %s\n", hm)
		fmt.Fprintf(&sb, "  have %s : %d ∣ %s := Nat.dvd_of_mod_eq_zero %s\n", hpt, el.prime, tVar, hm)
		if el.fromLeft {
			fmt.Fprintf(&sb, "  have %s : %s * %d ∣ %s := Nat.dvd_trans (by rw [%s]; exact Nat.mul_dvd_mul_left %s %s) (Nat.gcd_dvd_left %s %s)\n",
				hdgp, g.String(), el.prime, atomA, ht, g.String(), hpt, atomA, atomB)
		} else {
			fmt.Fprintf(&sb, "  have %s : %s * %d ∣ %s := Nat.dvd_trans (by rw [%s]; exact Nat.mul_dvd_mul_left %s %s) (Nat.gcd_dvd_right %s %s)\n",
				hdgp, g.String(), el.prime, atomB, ht, g.String(), hpt, atomA, atomB)
		}
		fmt.Fprintf(&sb, "  rcases %s with ⟨%s, %s⟩\n", hdgp, sVar, hs)
		sb.WriteString("  omega\n")
	}

	hfin := freshLocalName("_hfin", used)
	htLe := freshLocalName("_ht_le", used)
	ht1 := freshLocalName("_ht1", used)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Fin %d, %d %% %s.val = 0 → %s%s.val = 1 := by decide\n",
		hfin, kFin, dInt+1, dInt, kFin, finHyps.String(), kFin)
	fmt.Fprintf(&sb, "have %s : %s ≤ %d := Nat.le_of_dvd (by decide) %s\n", htLe, tVar, dInt, htDvd)
	fmt.Fprintf(&sb, "have %s : %s = 1 := %s ⟨%s, by omega⟩ (Nat.mod_eq_zero_of_dvd %s) %s\n",
		ht1, tVar, hfin, tVar, htDvd, strings.Join(hnpNames, " "))
	fmt.Fprintf(&sb, "simp only [%s, %s, Nat.mul_one]", ht, ht1)
	return sb.String(), true
}

func gcdDescentDivideByVar(p *ratPoly, varIdx int) (*ratPoly, bool) {
	nv := len(p.vars)
	out := newRatPoly(p.vars)
	for k, c := range p.terms {
		if !c.IsInt() || c.Sign() < 0 {
			return nil, false
		}
		exps := parseMonoKey(k, nv)
		if exps[varIdx] < 1 {
			return nil, false
		}
		newExps := make([]int, nv)
		copy(newExps, exps)
		newExps[varIdx]--
		out.setExp(newExps, c)
	}
	return out, true
}

func tryEmitPolyShiftCoprime(order []string, argA, argB arithNode, pA, pB *ratPoly, atomA, atomB, gcdTerm string, flipped bool) (string, bool) {
	varIdx := make(map[string]int, len(order))
	for i, v := range order {
		varIdx[v] = i
	}
	onePoly := newRatPolyConst(order, big.NewRat(1, 1))

	checkSide := func(isRightVar bool, vName string, otherPoly *ratPoly) (string, bool) {
		idx, ok := varIdx[vName]
		if !ok {
			return "", false
		}
		diff := otherPoly.sub(onePoly)
		qPoly, okQ := gcdDescentDivideByVar(diff, idx)
		if !okQ || len(qPoly.terms) == 0 {
			return "", false
		}
		qStr, okQS := gcdDescentRenderRatPoly(qPoly)
		if !okQS {
			return "", false
		}
		qAtom := gcdDescentWrapAtom(qStr)
		used := make(map[string]bool, len(order)+10)
		for _, v := range order {
			used[v] = true
		}
		hMain := freshLocalName("_hm", used)
		hMul := freshLocalName("_hq", used)
		heq := freshLocalName("_heq", used)
		hMain2 := freshLocalName("_hm2", used)

		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
		if flipped {
			sb.WriteString("symm\n")
		}
		if isRightVar {
			// A = Q * B + 1
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.gcd_dvd_left %s %s\n", hMain, gcdTerm, atomA, atomA, atomB)
			fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
				hMul, gcdTerm, qAtom, atomB, atomA, atomB, atomB, qAtom)
			fmt.Fprintf(&sb, "have %s : %s = %s * %s + 1 := by apply Int.ofNat.inj; grind\n", heq, atomA, qAtom, atomB)
			fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + 1 := Eq.mp (congrArg (%s ∣ ·) %s) %s\n",
				hMain2, gcdTerm, qAtom, atomB, gcdTerm, heq, hMain)
			fmt.Fprintf(&sb, "exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right %s).mp %s)", hMul, hMain2)
		} else {
			// B = Q * A + 1
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.gcd_dvd_right %s %s\n", hMain, gcdTerm, atomB, atomA, atomB)
			fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
				hMul, gcdTerm, qAtom, atomA, atomA, atomB, atomA, qAtom)
			fmt.Fprintf(&sb, "have %s : %s = %s * %s + 1 := by apply Int.ofNat.inj; grind\n", heq, atomB, qAtom, atomA)
			fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + 1 := Eq.mp (congrArg (%s ∣ ·) %s) %s\n",
				hMain2, gcdTerm, qAtom, atomA, gcdTerm, heq, hMain)
			fmt.Fprintf(&sb, "exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right %s).mp %s)", hMul, hMain2)
		}
		return sb.String(), true
	}

	if vb, ok := argB.(varRef); ok {
		if body, ok := checkSide(true, vb.name, pA); ok {
			return body, true
		}
	}
	if va, ok := argA.(varRef); ok {
		if body, ok := checkSide(false, va.name, pB); ok {
			return body, true
		}
	}
	return "", false
}

// synthTwoVarGCDEquality handles:
//  1. Unimodular 2-variable linear GCD equalities:
//     `Nat.gcd (p*x + q*y) (r*x + s*y) = Nat.gcd x y` (|p*s - q*r| == 1),
//     or both sides unimodular linear forms in the same (x, y).
//  2. Polynomial-shift GCD equalities:
//     `Nat.gcd (x + Q * y) y = Nat.gcd x y` (and swapped arg/side orderings).
func synthTwoVarGCDEquality(order []string, callL, callR callArith) (string, bool) {
	if len(order) < 2 {
		return "", false
	}
	varIdx := make(map[string]int, len(order))
	for i, v := range order {
		varIdx[v] = i
	}

	isDistinctVarPair := func(c callArith) (string, string, bool) {
		v0, ok0 := c.args[0].(varRef)
		v1, ok1 := c.args[1].(varRef)
		if !ok0 || !ok1 || v0.name == v1.name {
			return "", "", false
		}
		return v0.name, v1.name, true
	}

	// Case 1: One side is `Nat.gcd x y` with distinct vars.
	if rx, ry, okR := isDistinctVarPair(callR); okR {
		if body, ok := synthGCDTransformToBase(order, varIdx, callL, rx, ry, false); ok {
			return body, true
		}
	}
	if lx, ly, okL := isDistinctVarPair(callL); okL {
		if body, ok := synthGCDTransformToBase(order, varIdx, callR, lx, ly, true); ok {
			return body, true
		}
	}

	// Case 2: Both sides are unimodular linear transforms of the same two variables (x, y).
	pLA, okLA := gcdDescentArithToRatPoly(callL.args[0], order, "", "", "", nil, gcdDescentMaxPow)
	pLB, okLB := gcdDescentArithToRatPoly(callL.args[1], order, "", "", "", nil, gcdDescentMaxPow)
	pRA, okRA := gcdDescentArithToRatPoly(callR.args[0], order, "", "", "", nil, gcdDescentMaxPow)
	pRB, okRB := gcdDescentArithToRatPoly(callR.args[1], order, "", "", "", nil, gcdDescentMaxPow)
	if !okLA || !okLB || !okRA || !okRB {
		return "", false
	}
	vset := make(map[int]bool)
	for _, poly := range []*ratPoly{pLA, pLB, pRA, pRB} {
		if gcdDescentPolyTotalDeg(poly) != 1 {
			return "", false
		}
		for _, idx := range gcdDescentPolyUsedVars(poly) {
			vset[idx] = true
		}
	}
	if len(vset) != 2 {
		return "", false
	}
	var idxs []int
	for idx := range vset {
		idxs = append(idxs, idx)
	}
	sort.Ints(idxs)
	xName, yName := order[idxs[0]], order[idxs[1]]

	used := make(map[string]bool, len(order)+30)
	for _, v := range order {
		used[v] = true
	}
	sLA, ok1 := gcdDescentRenderArith(callL.args[0])
	sLB, ok2 := gcdDescentRenderArith(callL.args[1])
	sRA, ok3 := gcdDescentRenderArith(callR.args[0])
	sRB, ok4 := gcdDescentRenderArith(callR.args[1])
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return "", false
	}
	aLA, aLB := gcdDescentWrapAtom(sLA), gcdDescentWrapAtom(sLB)
	aRA, aRB := gcdDescentWrapAtom(sRA), gcdDescentWrapAtom(sRB)

	if !gcdDescentHasCaret(callL.args[0]) && !gcdDescentHasCaret(callL.args[1]) &&
		!gcdDescentHasCaret(callR.args[0]) && !gcdDescentHasCaret(callR.args[1]) {
		proofL, okPL := buildUnimodularBlock(pLA, pLB, idxs[0], idxs[1], xName, yName, aLA, aLB, used)
		proofR, okPR := buildUnimodularBlock(pRA, pRB, idxs[0], idxs[1], xName, yName, aRA, aRB, used)
		if okPL && okPR {
			hL := freshLocalName("_hL_eq", used)
			hR := freshLocalName("_hR_eq", used)
			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
			fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s = Nat.gcd %s %s := by\n%s\n", hL, aLA, aLB, xName, yName, indentBlock(proofL, "  "))
			fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s = Nat.gcd %s %s := by\n%s\n", hR, aRA, aRB, xName, yName, indentBlock(proofR, "  "))
			fmt.Fprintf(&sb, "exact %s.trans %s.symm", hL, hR)
			return sb.String(), true
		}
	}
	return "", false
}

func synthGCDTransformToBase(order []string, varIdx map[string]int, transCall callArith, xName, yName string, flipped bool) (string, bool) {
	pA, okA := gcdDescentArithToRatPoly(transCall.args[0], order, "", "", "", nil, gcdDescentMaxPow)
	pB, okB := gcdDescentArithToRatPoly(transCall.args[1], order, "", "", "", nil, gcdDescentMaxPow)
	if !okA || !okB {
		return "", false
	}
	sA, okSA := gcdDescentRenderArith(transCall.args[0])
	sB, okSB := gcdDescentRenderArith(transCall.args[1])
	if !okSA || !okSB {
		return "", false
	}
	atomA, atomB := gcdDescentWrapAtom(sA), gcdDescentWrapAtom(sB)

	used := make(map[string]bool, len(order)+20)
	for _, v := range order {
		used[v] = true
	}

	// Subcase A: 2x2 unimodular linear transform (without `^`).
	if !gcdDescentHasCaret(transCall.args[0]) && !gcdDescentHasCaret(transCall.args[1]) {
		if proof, ok := buildUnimodularBlock(pA, pB, varIdx[xName], varIdx[yName], xName, yName, atomA, atomB, used); ok {
			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
			if flipped {
				sb.WriteString("symm\n")
			}
			sb.WriteString(proof)
			return sb.String(), true
		}
	}

	// Subcase B: Polynomial shift `Nat.gcd (x + Q * y) y = Nat.gcd x y` (any arg order).
	if proof, ok := buildPolyShiftGCDBlock(order, varIdx, transCall.args[0], transCall.args[1], pA, pB, atomA, atomB, xName, yName, used); ok {
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
		if flipped {
			sb.WriteString("symm\n")
		}
		sb.WriteString(proof)
		return sb.String(), true
	}
	return "", false
}

func buildUnimodularBlock(pA, pB *ratPoly, idxX, idxY int, xName, yName, atomA, atomB string, used map[string]bool) (string, bool) {
	p, q, ok1 := gcdDescentExtractHomogLinear2(pA, idxX, idxY)
	r, s, ok2 := gcdDescentExtractHomogLinear2(pB, idxX, idxY)
	if !ok1 || !ok2 {
		return "", false
	}
	ps := new(big.Int).Mul(p, s)
	qr := new(big.Int).Mul(q, r)
	det := new(big.Int).Sub(ps, qr)
	absDet := new(big.Int).Abs(det)
	if absDet.Cmp(big.NewInt(1)) != 0 {
		return "", false
	}

	baseGCD := fmt.Sprintf("Nat.gcd %s %s", xName, yName)
	transGCD := fmt.Sprintf("Nat.gcd %s %s", atomA, atomB)

	h1 := freshLocalName("_h1", used)
	h1p := freshLocalName("_h1p", used)
	heq1 := freshLocalName("_heq1", used)
	h2 := freshLocalName("_h2", used)
	h2p := freshLocalName("_h2p", used)
	heq2 := freshLocalName("_heq2", used)
	hR := freshLocalName("_hR", used)
	hA1 := freshLocalName("_hA1", used)
	hB1 := freshLocalName("_hB1", used)
	heqa := freshLocalName("_heqa", used)
	hsha := freshLocalName("_hsha", used)
	hda := freshLocalName("_hda", used)
	hA2 := freshLocalName("_hA2", used)
	hB2 := freshLocalName("_hB2", used)
	heqb := freshLocalName("_heqb", used)
	hshb := freshLocalName("_hshb", used)
	hdb := freshLocalName("_hdb", used)
	hL := freshLocalName("_hL", used)

	var sb strings.Builder
	// Direction 1: Nat.gcd x y ∣ Nat.gcd A B
	fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s * %s := Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)) (Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s))\n",
		h1p, baseGCD, p.String(), xName, q.String(), yName, xName, yName, xName, p.String(), xName, yName, yName, q.String())
	fmt.Fprintf(&sb, "have %s : %s = %s * %s + %s * %s := by omega\n", heq1, atomA, p.String(), xName, q.String(), yName)
	fmt.Fprintf(&sb, "have %s : %s ∣ %s := Eq.mp (congrArg (%s ∣ ·) %s.symm) %s\n", h1, baseGCD, atomA, baseGCD, heq1, h1p)

	fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s * %s := Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)) (Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s))\n",
		h2p, baseGCD, r.String(), xName, s.String(), yName, xName, yName, xName, r.String(), xName, yName, yName, s.String())
	fmt.Fprintf(&sb, "have %s : %s = %s * %s + %s * %s := by omega\n", heq2, atomB, r.String(), xName, s.String(), yName)
	fmt.Fprintf(&sb, "have %s : %s ∣ %s := Eq.mp (congrArg (%s ∣ ·) %s.symm) %s\n", h2, baseGCD, atomB, baseGCD, heq2, h2p)
	fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hR, baseGCD, transGCD, h1, h2)

	// Direction 2: Nat.gcd A B ∣ Nat.gcd x y (zero Nat subtraction!).
	if det.Sign() > 0 {
		// p*s - q*r = 1 => s*A = q*B + x and p*B = r*A + y
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
			hA1, transGCD, s.String(), atomA, atomA, atomB, atomA, s.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
			hB1, transGCD, q.String(), atomB, atomA, atomB, atomB, q.String())
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n", heqa, s.String(), atomA, q.String(), atomB, xName)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n", hsha, transGCD, q.String(), atomB, xName, transGCD, heqa, hA1)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", hda, transGCD, xName, hB1, hsha)

		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
			hA2, transGCD, r.String(), atomA, atomA, atomB, atomA, r.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
			hB2, transGCD, p.String(), atomB, atomA, atomB, atomB, p.String())
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n", heqb, p.String(), atomB, r.String(), atomA, yName)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n", hshb, transGCD, r.String(), atomA, yName, transGCD, heqb, hB2)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", hdb, transGCD, yName, hA2, hshb)
	} else {
		// q*r - p*s = 1 => q*B = s*A + x and r*A = p*B + y
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
			hA1, transGCD, s.String(), atomA, atomA, atomB, atomA, s.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
			hB1, transGCD, q.String(), atomB, atomA, atomB, atomB, q.String())
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n", heqa, q.String(), atomB, s.String(), atomA, xName)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n", hsha, transGCD, s.String(), atomA, xName, transGCD, heqa, hB1)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", hda, transGCD, xName, hA1, hsha)

		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
			hA2, transGCD, r.String(), atomA, atomA, atomB, atomA, r.String())
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
			hB2, transGCD, p.String(), atomB, atomA, atomB, atomB, p.String())
		fmt.Fprintf(&sb, "have %s : %s * %s = %s * %s + %s := by omega\n", heqb, r.String(), atomA, p.String(), atomB, yName)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n", hshb, transGCD, p.String(), atomB, yName, transGCD, heqb, hA2)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", hdb, transGCD, yName, hB2, hshb)
	}

	fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hL, transGCD, baseGCD, hda, hdb)
	fmt.Fprintf(&sb, "exact Nat.dvd_antisymm %s %s", hL, hR)
	return sb.String(), true
}

func buildPolyShiftGCDBlock(order []string, varIdx map[string]int, argA, argB arithNode, pA, pB *ratPoly, atomA, atomB, xName, yName string, used map[string]bool) (string, bool) {
	baseGCD := fmt.Sprintf("Nat.gcd %s %s", xName, yName)
	transGCD := fmt.Sprintf("Nat.gcd %s %s", atomA, atomB)

	tryCase := func(pivotIsLeft bool, pivotVar, otherVar string, shiftedPoly *ratPoly, shiftedAtom string) (string, bool) {
		pOther := newRatPoly(order)
		exps := make([]int, len(order))
		exps[varIdx[otherVar]] = 1
		pOther.setExp(exps, big.NewRat(1, 1))

		diff := shiftedPoly.sub(pOther)
		qPoly, okQ := gcdDescentDivideByVar(diff, varIdx[pivotVar])
		if !okQ || len(qPoly.terms) == 0 {
			return "", false
		}
		qStr, okQS := gcdDescentRenderRatPoly(qPoly)
		if !okQS {
			return "", false
		}
		qAtom := gcdDescentWrapAtom(qStr)

		var basePivotDvd, baseOtherDvd string
		if pivotVar == xName {
			basePivotDvd = fmt.Sprintf("(Nat.gcd_dvd_left %s %s)", xName, yName)
			baseOtherDvd = fmt.Sprintf("(Nat.gcd_dvd_right %s %s)", xName, yName)
		} else {
			basePivotDvd = fmt.Sprintf("(Nat.gcd_dvd_right %s %s)", xName, yName)
			baseOtherDvd = fmt.Sprintf("(Nat.gcd_dvd_left %s %s)", xName, yName)
		}
		var transPivotDvd, transShiftDvd string
		if pivotIsLeft {
			transPivotDvd = fmt.Sprintf("(Nat.gcd_dvd_left %s %s)", atomA, atomB)
			transShiftDvd = fmt.Sprintf("(Nat.gcd_dvd_right %s %s)", atomA, atomB)
		} else {
			transPivotDvd = fmt.Sprintf("(Nat.gcd_dvd_right %s %s)", atomA, atomB)
			transShiftDvd = fmt.Sprintf("(Nat.gcd_dvd_left %s %s)", atomA, atomB)
		}

		heq := freshLocalName("_heq", used)
		hBaseShp := freshLocalName("_hbsp", used)
		hBaseSh := freshLocalName("_hbs", used)
		hR := freshLocalName("_hR", used)
		hTransQ := freshLocalName("_htq", used)
		hTransSh := freshLocalName("_htsh", used)
		hTransOth := freshLocalName("_hto", used)
		hL := freshLocalName("_hL", used)

		var sb strings.Builder
		fmt.Fprintf(&sb, "have %s : %s = %s * %s + %s := by apply Int.ofNat.inj; grind\n",
			heq, shiftedAtom, qAtom, pivotVar, otherVar)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Nat.dvd_add (Nat.dvd_trans %s (Nat.dvd_mul_left %s %s)) %s\n",
			hBaseShp, baseGCD, qAtom, pivotVar, otherVar, basePivotDvd, pivotVar, qAtom, baseOtherDvd)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := Eq.mp (congrArg (%s ∣ ·) %s.symm) %s\n",
			hBaseSh, baseGCD, shiftedAtom, baseGCD, heq, hBaseShp)
		if pivotIsLeft {
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hR, baseGCD, transGCD, basePivotDvd, hBaseSh)
		} else {
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hR, baseGCD, transGCD, hBaseSh, basePivotDvd)
		}

		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s := Nat.dvd_trans %s (Nat.dvd_mul_left %s %s)\n",
			hTransQ, transGCD, qAtom, pivotVar, transPivotDvd, pivotVar, qAtom)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s * %s + %s := Eq.mp (congrArg (%s ∣ ·) %s) %s\n",
			hTransSh, transGCD, qAtom, pivotVar, otherVar, transGCD, heq, transShiftDvd)
		fmt.Fprintf(&sb, "have %s : %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", hTransOth, transGCD, otherVar, hTransQ, hTransSh)
		if pivotVar == xName {
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hL, transGCD, baseGCD, transPivotDvd, hTransOth)
		} else {
			fmt.Fprintf(&sb, "have %s : %s ∣ %s := Nat.dvd_gcd %s %s\n", hL, transGCD, baseGCD, hTransOth, transPivotDvd)
		}
		fmt.Fprintf(&sb, "exact Nat.dvd_antisymm %s %s", hL, hR)
		return sb.String(), true
	}

	if vb, ok := argB.(varRef); ok {
		if vb.name == yName {
			if out, ok := tryCase(false, yName, xName, pA, atomA); ok {
				return out, true
			}
		} else if vb.name == xName {
			if out, ok := tryCase(false, xName, yName, pA, atomA); ok {
				return out, true
			}
		}
	}
	if va, ok := argA.(varRef); ok {
		if va.name == xName {
			if out, ok := tryCase(true, xName, yName, pB, atomB); ok {
				return out, true
			}
		} else if va.name == yName {
			if out, ok := tryCase(true, yName, xName, pB, atomB); ok {
				return out, true
			}
		}
	}
	return "", false
}

// ============================================================================
// Engine 2: General Homogeneous GCD-Power Divisibility
// ============================================================================

type gcdPowerLHS struct {
	constFactor *big.Int
	hasGCD      bool
	varX        string
	varY        string
	power       int
	hasSwapped  bool
}

func parseGCDPowerLHS(node arithNode) (gcdPowerLHS, bool) {
	switch n := node.(type) {
	case intLit:
		if n.val.Sign() <= 0 {
			return gcdPowerLHS{}, false
		}
		return gcdPowerLHS{constFactor: new(big.Int).Set(n.val)}, true
	case callArith:
		if n.fn != "Nat.gcd" || len(n.args) != 2 {
			return gcdPowerLHS{}, false
		}
		vx, okX := n.args[0].(varRef)
		vy, okY := n.args[1].(varRef)
		if !okX || !okY {
			return gcdPowerLHS{}, false
		}
		return gcdPowerLHS{
			constFactor: big.NewInt(1),
			hasGCD:      true,
			varX:        vx.name,
			varY:        vy.name,
			power:       1,
		}, true
	case binArith:
		switch n.op {
		case tokStar:
			l, okL := parseGCDPowerLHS(n.left)
			r, okR := parseGCDPowerLHS(n.right)
			if !okL || !okR {
				return gcdPowerLHS{}, false
			}
			out := gcdPowerLHS{
				constFactor: new(big.Int).Mul(l.constFactor, r.constFactor),
				hasSwapped:  l.hasSwapped || r.hasSwapped,
			}
			if l.hasGCD && r.hasGCD {
				if l.varX == r.varX && l.varY == r.varY {
					out.hasGCD = true
					out.varX, out.varY = l.varX, l.varY
					out.power = l.power + r.power
				} else if l.varX == r.varY && l.varY == r.varX {
					out.hasGCD = true
					out.varX, out.varY = l.varX, l.varY
					out.power = l.power + r.power
					out.hasSwapped = true
				} else {
					return gcdPowerLHS{}, false
				}
			} else if l.hasGCD {
				out.hasGCD = true
				out.varX, out.varY = l.varX, l.varY
				out.power = l.power
			} else if r.hasGCD {
				out.hasGCD = true
				out.varX, out.varY = r.varX, r.varY
				out.power = r.power
			}
			if out.power > gcdDescentMaxPow {
				return gcdPowerLHS{}, false
			}
			return out, true
		case tokCaret:
			el, okE := n.right.(intLit)
			if !okE || !el.val.IsInt64() {
				return gcdPowerLHS{}, false
			}
			exp := int(el.val.Int64())
			if exp < 0 || exp > gcdDescentMaxPow {
				return gcdPowerLHS{}, false
			}
			base, okB := parseGCDPowerLHS(n.left)
			if !okB {
				return gcdPowerLHS{}, false
			}
			if exp == 0 {
				return gcdPowerLHS{constFactor: big.NewInt(1)}, true
			}
			newPow := base.power * exp
			if newPow > gcdDescentMaxPow {
				return gcdPowerLHS{}, false
			}
			cf := new(big.Int).Exp(base.constFactor, big.NewInt(int64(exp)), nil)
			return gcdPowerLHS{
				constFactor: cf,
				hasGCD:      base.hasGCD,
				varX:        base.varX,
				varY:        base.varY,
				power:       newPow,
				hasSwapped:  base.hasSwapped,
			}, true
		default:
			return gcdPowerLHS{}, false
		}
	default:
		return gcdPowerLHS{}, false
	}
}

func synthHomogeneousGCDPower(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") || !strings.Contains(stmt, "∣") {
		return "", false
	}
	if strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") ||
		strings.Contains(stmt, "∃") || strings.Contains(stmt, ": Int") {
		return "", false
	}

	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) == 0 || len(order) > 6 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}
	dvd, ok := body.(dvdProp)
	if !ok {
		return "", false
	}

	lhs, okLHS := parseGCDPowerLHS(dvd.left)
	if !okLHS || !lhs.hasGCD || lhs.power < 1 || lhs.constFactor.Sign() <= 0 {
		return "", false
	}

	used := make(map[string]bool, len(order)+10)
	for _, v := range order {
		used[v] = true
	}
	gVar := freshLocalName("_g", used)
	xaVar := freshLocalName("_xa", used)
	hxa := freshLocalName("_hxa", used)
	var xbVar, hxb string
	if lhs.varX != lhs.varY {
		xbVar = freshLocalName("_xb", used)
		hxb = freshLocalName("_hxb", used)
	}

	// Build extended variable list: order + [gVar] (for any Nat.gcd x y in RHS).
	extVars := make([]string, len(order)+1)
	copy(extVars, order)
	extVars[len(order)] = gVar
	idxG := len(order)

	idxX, idxY := -1, -1
	for i, v := range order {
		if v == lhs.varX {
			idxX = i
		}
		if v == lhs.varY {
			idxY = i
		}
	}
	if idxX < 0 || idxY < 0 {
		return "", false
	}

	rhsSwapped := false
	rhsPoly, okRHS := gcdDescentArithToRatPoly(dvd.right, extVars, lhs.varX, lhs.varY, gVar, &rhsSwapped, gcdDescentMaxPow)
	if !okRHS {
		return "", false
	}
	needComm := (lhs.hasSwapped || rhsSwapped) && lhs.varX != lhs.varY

	// Trivial zero RHS: `lhs ∣ 0`.
	if len(rhsPoly.terms) == 0 {
		underscores := make([]string, len(order))
		for i := range underscores {
			underscores[i] = "_"
		}
		return fmt.Sprintf("intro %s\nexact Nat.dvd_zero _", strings.Join(underscores, " ")), true
	}

	// Build quotient polynomial Q in (gVar, xaVar, [xbVar], other bound vars).
	// Soundness guard: EVERY nonzero monomial MUST have nonneg integer coeff
	// divisible by lhs.constFactor AND total (varX, varY, gVar) degree >= lhs.power.
	qVars := make([]string, len(order)+1)
	copy(qVars, order)
	qVars[idxX] = xaVar
	if lhs.varX != lhs.varY {
		qVars[idxY] = xbVar
	}
	qVars[idxG] = gVar

	qPoly := newRatPoly(qVars)
	nv := len(extVars)
	for k, c := range rhsPoly.terms {
		if !c.IsInt() || c.Sign() <= 0 {
			return "", false
		}
		coeff := new(big.Int).Set(c.Num())
		if !gcdDescentBigDivides(lhs.constFactor, coeff) {
			return "", false
		}
		exps := parseMonoKey(k, nv)
		var deg int
		if lhs.varX == lhs.varY {
			deg = exps[idxX] + exps[idxG]
		} else {
			deg = exps[idxX] + exps[idxY] + exps[idxG]
		}
		if deg < lhs.power {
			return "", false // Soundness guard: degree < k!
		}
		newExps := make([]int, nv)
		copy(newExps, exps)
		newExps[idxG] = deg - lhs.power
		qCoeff := new(big.Int).Quo(coeff, lhs.constFactor)
		qPoly.addExp(newExps, new(big.Rat).SetInt(qCoeff))
	}

	qStr, okQ := gcdDescentRenderRatPoly(qPoly)
	if !okQ {
		return "", false
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	if needComm {
		fmt.Fprintf(&sb, "simp only [Nat.gcd_comm %s %s]\n", lhs.varY, lhs.varX)
	}
	if lhs.varX == lhs.varY {
		fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.gcd_dvd_left %s %s\n", xaVar, hxa, lhs.varX, lhs.varX)
		fmt.Fprintf(&sb, "generalize Nat.gcd %s %s = %s at %s ⊢\n", lhs.varX, lhs.varX, gVar, hxa)
		fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", qStr)
		fmt.Fprintf(&sb, "rw [%s]\n", hxa)
	} else {
		fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.gcd_dvd_left %s %s\n", xaVar, hxa, lhs.varX, lhs.varY)
		fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.gcd_dvd_right %s %s\n", xbVar, hxb, lhs.varX, lhs.varY)
		fmt.Fprintf(&sb, "generalize Nat.gcd %s %s = %s at %s %s ⊢\n", lhs.varX, lhs.varY, gVar, hxa, hxb)
		fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", qStr)
		fmt.Fprintf(&sb, "rw [%s, %s]\n", hxa, hxb)
	}
	sb.WriteString("apply Int.ofNat.inj\n")
	sb.WriteString("grind")
	return sb.String(), true
}

// ============================================================================
// Engine 3: General Prime k-th Root Irrationality / Infinite Descent
// ============================================================================

type gcdDescentHyp struct {
	name string
	node propNode
}

type gcdDescentPrenex struct {
	introNames  []string // exact order of intro binders (Nat vars + top-level hyps)
	natVars     []string
	rcasesLines []string
	hyps        []gcdDescentHyp
	conc        propNode
	used        map[string]bool
}

// parseNatPrenexImps parses arbitrary interleaved `∀ (... : Nat), H → ∀ (... : Nat), ... → conc`
// statements and flattens conjunctive hypotheses `H1 ∧ H2` via `rcases`.
func parseNatPrenexImps(stmt string) (gcdDescentPrenex, bool) {
	toks, err := lexCex(stmt)
	if err != nil {
		return gcdDescentPrenex{}, false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	var (
		introNames []string
		natVars    []string
		rawHyps    []gcdDescentHyp
		used       = make(map[string]bool)
		hypIdx     int
		conc       propNode
	)

	// Pre-collect all bound Nat variable names later? No, each forall introduces
	// fresh vars; avoid colliding hyp names with any identifier token in stmt.
	for _, tk := range toks {
		if tk.kind == tokIdent {
			used[tk.text] = true
		}
	}

	for {
		if p.peek().kind == tokForall {
			qs, err := p.parseQuantifiersOfType("Nat")
			if err != nil || len(qs) == 0 {
				return gcdDescentPrenex{}, false
			}
			for _, v := range qs {
				if p.vars[v] {
					return gcdDescentPrenex{}, false
				}
				p.vars[v] = true
				natVars = append(natVars, v)
				introNames = append(introNames, v)
				used[v] = true
			}
			if len(natVars) > 6 {
				return gcdDescentPrenex{}, false
			}
			continue
		}

		// Parse an antecedent or conclusion (parseOr stops before `→`).
		node, err := p.parseOr()
		if err != nil {
			return gcdDescentPrenex{}, false
		}
		if p.peek().kind == tokArrow {
			p.next()
			hName := freshLocalName(fmt.Sprintf("_h%d", hypIdx), used)
			hypIdx++
			introNames = append(introNames, hName)
			rawHyps = append(rawHyps, gcdDescentHyp{name: hName, node: node})
			continue
		}
		if p.peek().kind != tokEOF {
			return gcdDescentPrenex{}, false
		}
		conc = node
		break
	}

	// Unwrap any parenthesized top-level implications `H1 → H2 → ... → C`.
	for {
		bp, isImp := conc.(binProp)
		if !isImp || bp.op != tokArrow {
			break
		}
		hName := freshLocalName(fmt.Sprintf("_h%d", hypIdx), used)
		hypIdx++
		introNames = append(introNames, hName)
		rawHyps = append(rawHyps, gcdDescentHyp{name: hName, node: bp.left})
		conc = bp.right
	}

	if len(natVars) < 2 {
		return gcdDescentPrenex{}, false
	}

	var (
		rcasesLines []string
		flatHyps    []gcdDescentHyp
	)
	var flatten func(node propNode, name string)
	flatten = func(node propNode, name string) {
		if bp, ok := node.(binProp); ok && bp.op == tokAnd {
			lName := freshLocalName(name+"_l", used)
			rName := freshLocalName(name+"_r", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, lName, rName))
			flatten(bp.left, lName)
			flatten(bp.right, rName)
			return
		}
		flatHyps = append(flatHyps, gcdDescentHyp{name: name, node: node})
	}
	for _, h := range rawHyps {
		flatten(h.node, h.name)
	}

	return gcdDescentPrenex{
		introNames:  introNames,
		natVars:     natVars,
		rcasesLines: rcasesLines,
		hyps:        flatHyps,
		conc:        conc,
		used:        used,
	}, true
}

type natMonomial struct {
	coeff *big.Int
	exps  map[string]int
}

func parseNatMonomial(node arithNode) (natMonomial, bool) {
	switch n := node.(type) {
	case intLit:
		if n.val.Sign() < 0 {
			return natMonomial{}, false
		}
		return natMonomial{coeff: new(big.Int).Set(n.val), exps: map[string]int{}}, true
	case varRef:
		return natMonomial{coeff: big.NewInt(1), exps: map[string]int{n.name: 1}}, true
	case binArith:
		switch n.op {
		case tokStar:
			l, okL := parseNatMonomial(n.left)
			r, okR := parseNatMonomial(n.right)
			if !okL || !okR {
				return natMonomial{}, false
			}
			c := new(big.Int).Mul(l.coeff, r.coeff)
			if c.BitLen() > 60 {
				return natMonomial{}, false
			}
			exps := make(map[string]int, len(l.exps)+len(r.exps))
			for k, v := range l.exps {
				if v > 0 {
					exps[k] += v
				}
			}
			for k, v := range r.exps {
				if v > 0 {
					exps[k] += v
				}
			}
			return natMonomial{coeff: c, exps: exps}, true
		case tokCaret:
			el, okE := n.right.(intLit)
			if !okE || !el.val.IsInt64() {
				return natMonomial{}, false
			}
			exp := int(el.val.Int64())
			if exp < 0 || exp > gcdDescentMaxPow {
				return natMonomial{}, false
			}
			base, okB := parseNatMonomial(n.left)
			if !okB {
				return natMonomial{}, false
			}
			if exp == 0 {
				return natMonomial{coeff: big.NewInt(1), exps: map[string]int{}}, true
			}
			if base.coeff.Cmp(big.NewInt(1)) > 0 && base.coeff.BitLen()*exp > 60 {
				return natMonomial{}, false
			}
			c := new(big.Int).Exp(base.coeff, big.NewInt(int64(exp)), nil)
			exps := make(map[string]int, len(base.exps))
			for k, v := range base.exps {
				if v*exp > 24 {
					return natMonomial{}, false
				}
				if v > 0 {
					exps[k] = v * exp
				}
			}
			return natMonomial{coeff: c, exps: exps}, true
		default:
			return natMonomial{}, false
		}
	default:
		return natMonomial{}, false
	}
}

type primeDescentMatch struct {
	symbolic      bool
	pVar          string // symbolic prime variable name
	primeHypName  string // hypothesis name for `NoetherPrime pVar`
	concreteP     int64  // concrete prime factor (when !symbolic)
	concreteCofac int64  // cofactor m >= 1 with p ∤ m (when !symbolic)
	aVar          string // pure-power variable: aVar ^ k = ...
	bVar          string // multiplied variable: ... = p^r * (m *) bVar ^ k
	k             int    // root degree >= 2
	r             int    // prime exponent 1 <= r < k
}

func matchPrimeDescentEq(lhs, rhs arithNode, primeHyps map[string]string) (primeDescentMatch, bool) {
	mL, okL := parseNatMonomial(lhs)
	mR, okR := parseNatMonomial(rhs)
	if !okL || !okR {
		return primeDescentMatch{}, false
	}

	tryOrient := func(pureSide, mulSide natMonomial) (primeDescentMatch, bool) {
		// Pure side must be `1 * aVar ^ k` with k >= 2.
		if pureSide.coeff.Cmp(big.NewInt(1)) != 0 || len(pureSide.exps) != 1 {
			return primeDescentMatch{}, false
		}
		var aVar string
		var k int
		for v, e := range pureSide.exps {
			aVar, k = v, e
		}
		if k < 2 || k > gcdDescentMaxPow {
			return primeDescentMatch{}, false
		}

		// Case 1: Symbolic `NoetherPrime pVar` -> mulSide is `1 * pVar^r * bVar^k` with 1 <= r < k.
		if mulSide.coeff.Cmp(big.NewInt(1)) == 0 && len(mulSide.exps) == 2 {
			for pVar, pHyp := range primeHyps {
				if pVar == aVar {
					continue
				}
				r, hasP := mulSide.exps[pVar]
				if !hasP {
					continue
				}
				// Find the other variable bVar.
				var bVar string
				var kb int
				for v, e := range mulSide.exps {
					if v != pVar {
						bVar, kb = v, e
					}
				}
				if bVar == "" || bVar == aVar || bVar == pVar {
					continue
				}
				if kb != k {
					continue
				}
				// Strict validity guard: 1 <= r < k (reject r == 0 or r >= k!).
				if r < 1 || r >= k {
					continue
				}
				return primeDescentMatch{
					symbolic:     true,
					pVar:         pVar,
					primeHypName: pHyp,
					aVar:         aVar,
					bVar:         bVar,
					k:            k,
					r:            r,
				}, true
			}
		}

		// Case 2: Concrete constant multiplier `c * bVar ^ k` (no prime variable).
		if len(mulSide.exps) == 1 && mulSide.coeff.IsInt64() {
			c := mulSide.coeff.Int64()
			if c < 2 || c > 1_000_000 {
				return primeDescentMatch{}, false
			}
			var bVar string
			var kb int
			for v, e := range mulSide.exps {
				bVar, kb = v, e
			}
			if bVar == "" || bVar == aVar || kb != k {
				return primeDescentMatch{}, false
			}
			// Find smallest prime p <= 257 dividing c with 1 <= v_p(c) < k.
			rem := c
			for d := int64(2); d*d <= rem && d <= 257; d++ {
				if rem%d == 0 {
					e := 0
					for rem%d == 0 {
						rem /= d
						e++
					}
					if e >= 1 && e < k {
						pw := int64(1)
						for i := 0; i < e; i++ {
							pw *= d
						}
						return primeDescentMatch{
							symbolic:      false,
							concreteP:     d,
							concreteCofac: c / pw,
							aVar:          aVar,
							bVar:          bVar,
							k:             k,
							r:             e,
						}, true
					}
				}
			}
			if rem > 1 && rem <= 257 {
				// rem itself is a prime factor with exponent 1 (< k since k >= 2).
				return primeDescentMatch{
					symbolic:      false,
					concreteP:     rem,
					concreteCofac: c / rem,
					aVar:          aVar,
					bVar:          bVar,
					k:             k,
					r:             1,
				}, true
			}
		}
		return primeDescentMatch{}, false
	}

	if m, ok := tryOrient(mL, mR); ok {
		return m, true
	}
	if m, ok := tryOrient(mR, mL); ok {
		return m, true
	}
	return primeDescentMatch{}, false
}

func isVarZeroEq(node propNode, varName string) bool {
	cmp, ok := node.(cmpProp)
	if !ok || cmp.op != tokEq {
		return false
	}
	if v, ok := cmp.left.(varRef); ok && v.name == varName {
		if z, okZ := cmp.right.(intLit); okZ && z.val.Sign() == 0 {
			return true
		}
	}
	if v, ok := cmp.right.(varRef); ok && v.name == varName {
		if z, okZ := cmp.left.(intLit); okZ && z.val.Sign() == 0 {
			return true
		}
	}
	return false
}

// matchZeroConclusion checks whether conc is strictly implied by `aVar = 0 ∧ bVar = 0`
// and reports whether conc is a conjunction (`_ ∧ _`) so we know whether to emit
// `refine ⟨by omega, by omega⟩` vs `omega`.
func matchZeroConclusion(conc propNode, aVar, bVar string) (isAnd bool, ok bool) {
	if isVarZeroEq(conc, aVar) || isVarZeroEq(conc, bVar) {
		return false, true
	}
	if bp, isBin := conc.(binProp); isBin && bp.op == tokAnd {
		if (isVarZeroEq(bp.left, aVar) && isVarZeroEq(bp.right, bVar)) ||
			(isVarZeroEq(bp.left, bVar) && isVarZeroEq(bp.right, aVar)) {
			return true, true
		}
	}
	if cmp, isCmp := conc.(cmpProp); isCmp && cmp.op == tokEq {
		checkSum := func(sumNode, zeroNode arithNode) bool {
			z, okZ := zeroNode.(intLit)
			if !okZ || z.val.Sign() != 0 {
				return false
			}
			ba, okBA := sumNode.(binArith)
			if !okBA || ba.op != tokPlus {
				return false
			}
			vl, okL := ba.left.(varRef)
			vr, okR := ba.right.(varRef)
			if !okL || !okR {
				return false
			}
			return (vl.name == aVar && vr.name == bVar) || (vl.name == bVar && vr.name == aVar)
		}
		if checkSum(cmp.left, cmp.right) || checkSum(cmp.right, cmp.left) {
			return false, true
		}
	}
	return false, false
}

// isLinearOmegaPropOn checks that node is a linear Nat proposition mentioning
// only variables in allowedSet (so omega can derive False when all are 0).
func isLinearOmegaPropOn(node propNode, allowed map[string]bool) bool {
	var checkArith func(a arithNode) bool
	checkArith = func(a arithNode) bool {
		switch x := a.(type) {
		case intLit:
			return true
		case varRef:
			return allowed[x.name]
		case binArith:
			if x.op == tokPlus {
				return checkArith(x.left) && checkArith(x.right)
			}
			if x.op == tokStar {
				_, lInt := x.left.(intLit)
				_, rInt := x.right.(intLit)
				return (lInt && checkArith(x.right)) || (rInt && checkArith(x.left))
			}
			return false
		default:
			return false
		}
	}
	switch n := node.(type) {
	case cmpProp:
		return checkArith(n.left) && checkArith(n.right)
	case notProp:
		return isLinearOmegaPropOn(n.sub, allowed)
	case binProp:
		if n.op == tokAnd || n.op == tokOr {
			return isLinearOmegaPropOn(n.left, allowed) && isLinearOmegaPropOn(n.right, allowed)
		}
		return false
	default:
		return false
	}
}

func synthPrimeRootDescent(stmt string) (string, bool) {
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∣") ||
		strings.Contains(stmt, "%") || strings.Contains(stmt, "Nat.gcd") ||
		strings.Contains(stmt, "noetherFib") || strings.Contains(stmt, "noetherFact") ||
		strings.Contains(stmt, "noetherChoose") || strings.Contains(stmt, "noetherSum") ||
		strings.Contains(stmt, "noetherDeg") || strings.Contains(stmt, "∃") {
		return "", false
	}

	prenex, ok := parseNatPrenexImps(stmt)
	if !ok {
		return "", false
	}

	// Collect all `NoetherPrime <var>` hypotheses.
	primeHyps := make(map[string]string)
	for _, h := range prenex.hyps {
		if pp, isPrime := h.node.(primeProp); isPrime {
			if vr, isVar := pp.arg.(varRef); isVar {
				if _, exists := primeHyps[vr.name]; !exists {
					primeHyps[vr.name] = h.name
				}
			}
		}
	}

	// Mode A: Direct equation hypothesis + zero conclusion.
	for _, h := range prenex.hyps {
		cmp, isCmp := h.node.(cmpProp)
		if !isCmp || cmp.op != tokEq {
			continue
		}
		m, matched := matchPrimeDescentEq(cmp.left, cmp.right, primeHyps)
		if !matched {
			continue
		}
		isAnd, okConc := matchZeroConclusion(prenex.conc, m.aVar, m.bVar)
		if !okConc {
			continue
		}
		return emitPrimeRootDescentProof(prenex, m, h.name, false, isAnd), true
	}

	// Mode B: Contrapositive conclusion `LHS ≠ RHS` or `¬ (LHS = RHS)` with a
	// linear nonzero/positivity hypothesis on `{aVar, bVar}` falsified at (0, 0).
	var neqL, neqR arithNode
	hasNeqConc := false
	if cmp, isCmp := prenex.conc.(cmpProp); isCmp && cmp.op == tokNeq {
		neqL, neqR, hasNeqConc = cmp.left, cmp.right, true
	} else if np, isNot := prenex.conc.(notProp); isNot {
		if cmp, isCmp := np.sub.(cmpProp); isCmp && cmp.op == tokEq {
			neqL, neqR, hasNeqConc = cmp.left, cmp.right, true
		}
	}
	if hasNeqConc {
		m, matched := matchPrimeDescentEq(neqL, neqR, primeHyps)
		if matched {
			allowed := map[string]bool{m.aVar: true, m.bVar: true}
			zeroEnv := map[string]*big.Int{m.aVar: big.NewInt(0), m.bVar: big.NewInt(0)}
			hasContradictionHyp := false
			for _, h := range prenex.hyps {
				if !isLinearOmegaPropOn(h.node, allowed) {
					continue
				}
				val, err := h.node.eval(zeroEnv)
				if err == nil && !val {
					hasContradictionHyp = true
					break
				}
			}
			if hasContradictionHyp {
				eqHyp := freshLocalName("_heq_in", prenex.used)
				return emitPrimeRootDescentProof(prenex, m, eqHyp, true, false), true
			}
		}
	}

	return "", false
}

func emitPrimeRootDescentProof(prenex gcdDescentPrenex, m primeDescentMatch, eqHypName string, introEq, andGoal bool) string {
	used := prenex.used
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(prenex.introNames, " "))
	for _, rc := range prenex.rcasesLines {
		sb.WriteString(rc)
		sb.WriteByte('\n')
	}
	if introEq {
		fmt.Fprintf(&sb, "intro %s\n", eqHypName)
	}

	// Prime expression and primality facts (2 ≤ p and divisor dichotomy).
	hp2 := freshLocalName("_hp2", used)
	hpDiv := freshLocalName("_hp_div", used)
	var pExpr string
	if m.symbolic {
		pExpr = m.pVar
		dVar := freshLocalName("_d", used)
		fmt.Fprintf(&sb, "have %s : 2 ≤ %s := %s.1\n", hp2, pExpr, m.primeHypName)
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ∣ %s → %s = 1 ∨ %s = %s := %s.2\n", hpDiv, dVar, dVar, pExpr, dVar, dVar, pExpr, m.primeHypName)
	} else {
		pExpr = fmt.Sprintf("%d", m.concreteP)
		dVar := freshLocalName("_d", used)
		hd := freshLocalName("_hd", used)
		hle := freshLocalName("_hle", used)
		hfin := freshLocalName("_hfin", used)
		kFin := freshLocalName("_k", used)
		fmt.Fprintf(&sb, "have %s : 2 ≤ %s := by decide\n", hp2, pExpr)
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ∣ %s → %s = 1 ∨ %s = %s := by\n", hpDiv, dVar, dVar, pExpr, dVar, dVar, pExpr)
		fmt.Fprintf(&sb, "  intro %s %s\n", dVar, hd)
		fmt.Fprintf(&sb, "  have %s : %s ≤ %s := Nat.le_of_dvd (by decide) %s\n", hle, dVar, pExpr, hd)
		fmt.Fprintf(&sb, "  have %s : ∀ %s : Fin %d, %s %% %s.val = 0 → %s.val = 1 ∨ %s.val = %s := by decide\n",
			hfin, kFin, m.concreteP+1, pExpr, kFin, kFin, kFin, pExpr)
		fmt.Fprintf(&sb, "  exact %s ⟨%s, by omega⟩ (Nat.mod_eq_zero_of_dvd %s)\n", hfin, dVar, hd)
	}

	// Inline Euclid's lemma: p ∣ x * y → p ∣ x ∨ p ∣ y.
	hpDvdMul := freshLocalName("_hp_dvd_mul", used)
	xL := freshLocalName("_x", used)
	yL := freshLocalName("_y", used)
	hdvd := freshLocalName("_hdvd", used)
	hg := freshLocalName("_hg", used)
	h1 := freshLocalName("_h1", used)
	hpeq := freshLocalName("_hpeq", used)

	fmt.Fprintf(&sb, "have %s : ∀ %s %s : Nat, %s ∣ %s * %s → %s ∣ %s ∨ %s ∣ %s := by\n",
		hpDvdMul, xL, yL, pExpr, xL, yL, pExpr, xL, pExpr, yL)
	fmt.Fprintf(&sb, "  intro %s %s %s\n", xL, yL, hdvd)
	fmt.Fprintf(&sb, "  have %s : Nat.gcd %s %s ∣ %s := Nat.gcd_dvd_left %s %s\n", hg, pExpr, xL, pExpr, pExpr, xL)
	fmt.Fprintf(&sb, "  rcases %s (Nat.gcd %s %s) %s with %s | %s\n", hpDiv, pExpr, xL, hg, h1, hpeq)
	sb.WriteString("  · right\n")
	fmt.Fprintf(&sb, "    exact Nat.Coprime.dvd_of_dvd_mul_left %s %s\n", h1, hdvd)
	sb.WriteString("  · left\n")
	fmt.Fprintf(&sb, "    rw [← %s]\n", hpeq)
	fmt.Fprintf(&sb, "    exact Nat.gcd_dvd_right %s %s\n", pExpr, xL)

	// Inline prime-divides-power lemma: ∀ m x, p ∣ x ^ m → p ∣ x.
	hpDvdPow := freshLocalName("_hp_dvd_pow", used)
	mL := freshLocalName("_m", used)
	ihL := freshLocalName("_ih", used)
	hle0 := freshLocalName("_hle0", used)
	hL1 := freshLocalName("_hL1", used)
	hL2 := freshLocalName("_hL2", used)

	fmt.Fprintf(&sb, "have %s : ∀ %s %s : Nat, %s ∣ %s ^ %s → %s ∣ %s := by\n",
		hpDvdPow, mL, xL, pExpr, xL, mL, pExpr, xL)
	fmt.Fprintf(&sb, "  intro %s %s %s\n", mL, xL, hdvd)
	fmt.Fprintf(&sb, "  induction %s with\n", mL)
	sb.WriteString("  | zero =>\n")
	fmt.Fprintf(&sb, "    simp only [Nat.pow_zero] at %s\n", hdvd)
	fmt.Fprintf(&sb, "    have %s := Nat.le_of_dvd (by decide) %s\n", hle0, hdvd)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", mL, ihL)
	fmt.Fprintf(&sb, "    rw [Nat.pow_succ] at %s\n", hdvd)
	fmt.Fprintf(&sb, "    rcases %s (%s ^ %s) %s %s with %s | %s\n", hpDvdMul, xL, mL, xL, hdvd, hL1, hL2)
	fmt.Fprintf(&sb, "    · exact %s %s\n", ihL, hL1)
	fmt.Fprintf(&sb, "    · exact %s\n", hL2)

	// Strong descent induction on s = x + y.
	hpPos := freshLocalName("_hp_pos", used)
	hdesc := freshLocalName("_hdesc", used)
	sVar := freshLocalName("_s", used)
	hs := freshLocalName("_hs", used)
	heq := freshLocalName("_heq", used)
	h0 := freshLocalName("_h0", used)
	hpDvdXk := freshLocalName("_hp_dvd_xk", used)
	xq := freshLocalName("_xq", used)
	hxq := freshLocalName("_hxq", used)
	heq1 := freshLocalName("_heq1", used)
	heq2 := freshLocalName("_heq2", used)
	hpDvdYk := freshLocalName("_hp_dvd_yk", used)
	yq := freshLocalName("_yq", used)
	hyq := freshLocalName("_hyq", used)
	heq3 := freshLocalName("_heq3", used)
	heq4 := freshLocalName("_heq4", used)
	hxGe := freshLocalName("_hx_ge", used)
	hyGe := freshLocalName("_hy_ge", used)
	hsub := freshLocalName("_hsub", used)
	hxq0 := freshLocalName("_hxq0", used)
	hyq0 := freshLocalName("_hyq0", used)

	k := m.k
	r := m.r
	kr := k - r

	fmt.Fprintf(&sb, "have %s : 0 < %s := by omega\n", hpPos, pExpr)

	useCofac := !m.symbolic && m.concreteCofac > 1
	var rhsPat func(yName string) string
	if useCofac {
		rhsPat = func(yName string) string {
			return fmt.Sprintf("%s ^ %d * (%d * %s ^ %d)", pExpr, r, m.concreteCofac, yName, k)
		}
	} else {
		rhsPat = func(yName string) string {
			return fmt.Sprintf("%s ^ %d * %s ^ %d", pExpr, r, yName, k)
		}
	}

	fmt.Fprintf(&sb, "have %s : ∀ %s %s %s : Nat, %s + %s ≤ %s → %s ^ %d = %s → %s = 0 ∧ %s = 0 := by\n",
		hdesc, sVar, xL, yL, xL, yL, sVar, xL, k, rhsPat(yL), xL, yL)
	fmt.Fprintf(&sb, "  intro %s\n", sVar)
	fmt.Fprintf(&sb, "  induction %s with\n", sVar)
	sb.WriteString("  | zero =>\n")
	fmt.Fprintf(&sb, "    intro %s %s %s _\n", xL, yL, hs)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", mL, ihL)
	fmt.Fprintf(&sb, "    intro %s %s %s %s\n", xL, yL, hs, heq)
	fmt.Fprintf(&sb, "    by_cases %s : %s + %s = 0\n", h0, xL, yL)
	sb.WriteString("    · omega\n")

	if !useCofac {
		// Clean O(1)-rewrite descent for `x^k = p^r * y^k` (symbolic p or concrete prime power).
		if m.symbolic {
			fmt.Fprintf(&sb, "    · have %s : %s ∣ %s ^ %d := ⟨%s ^ %d * %s ^ %d, by rw [%s, @Nat.pow_succ' %s %d, Nat.mul_assoc]⟩\n",
				hpDvdXk, pExpr, xL, k, pExpr, r-1, yL, k, heq, pExpr, r-1)
		} else {
			fmt.Fprintf(&sb, "    · have %s : %s ∣ %s ^ %d := ⟨%s ^ %d * %s ^ %d, by rw [%s]; apply Int.ofNat.inj; grind⟩\n",
				hpDvdXk, pExpr, xL, k, pExpr, r-1, yL, k, heq)
		}
		fmt.Fprintf(&sb, "      obtain ⟨%s, %s⟩ := %s %d %s %s\n", xq, hxq, hpDvdPow, k, xL, hpDvdXk)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * (%s ^ %d * %s ^ %d) = %s ^ %d * %s ^ %d := by\n",
			heq1, pExpr, r, pExpr, kr, xq, k, pExpr, r, yL, k)
		fmt.Fprintf(&sb, "        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_pow, ← %s]\n", hxq)
		fmt.Fprintf(&sb, "        exact %s\n", heq)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * %s ^ %d = %s ^ %d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos %s) %s\n",
			heq2, pExpr, kr, xq, k, yL, k, hpPos, heq1)
		if m.symbolic {
			fmt.Fprintf(&sb, "      have %s : %s ∣ %s ^ %d := ⟨%s ^ %d * %s ^ %d, by rw [← %s, @Nat.pow_succ' %s %d, Nat.mul_assoc]⟩\n",
				hpDvdYk, pExpr, yL, k, pExpr, kr-1, xq, k, heq2, pExpr, kr-1)
		} else {
			fmt.Fprintf(&sb, "      have %s : %s ∣ %s ^ %d := ⟨%s ^ %d * %s ^ %d, by rw [← %s]; apply Int.ofNat.inj; grind⟩\n",
				hpDvdYk, pExpr, yL, k, pExpr, kr-1, xq, k, heq2)
		}
		fmt.Fprintf(&sb, "      obtain ⟨%s, %s⟩ := %s %d %s %s\n", yq, hyq, hpDvdPow, k, yL, hpDvdYk)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * %s ^ %d = %s ^ %d * (%s ^ %d * %s ^ %d) := by\n",
			heq3, pExpr, kr, xq, k, pExpr, kr, pExpr, r, yq, k)
		fmt.Fprintf(&sb, "        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_pow, ← %s]\n", hyq)
		fmt.Fprintf(&sb, "        exact %s\n", heq2)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d = %s ^ %d * %s ^ %d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos %s) %s\n",
			heq4, xq, k, pExpr, r, yq, k, hpPos, heq3)
	} else {
		// Concrete composite cofactor m > 1 with p ∤ m: `x^k = p^r * (m * y^k)`.
		hpDvdMyk := freshLocalName("_hp_dvd_myk", used)
		hbad := freshLocalName("_hbad", used)
		hok := freshLocalName("_hok", used)
		hmod := freshLocalName("_hmod", used)
		hstep := freshLocalName("_hstep", used)

		fmt.Fprintf(&sb, "    · have %s : %s ∣ %s ^ %d := ⟨%s ^ %d * (%d * %s ^ %d), by rw [%s]; apply Int.ofNat.inj; grind⟩\n",
			hpDvdXk, pExpr, xL, k, pExpr, r-1, m.concreteCofac, yL, k, heq)
		fmt.Fprintf(&sb, "      obtain ⟨%s, %s⟩ := %s %d %s %s\n", xq, hxq, hpDvdPow, k, xL, hpDvdXk)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * (%s ^ %d * %s ^ %d) = %s ^ %d * (%d * %s ^ %d) := by\n",
			heq1, pExpr, r, pExpr, kr, xq, k, pExpr, r, m.concreteCofac, yL, k)
		fmt.Fprintf(&sb, "        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_pow, ← %s]\n", hxq)
		fmt.Fprintf(&sb, "        exact %s\n", heq)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * %s ^ %d = %d * %s ^ %d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos %s) %s\n",
			heq2, pExpr, kr, xq, k, m.concreteCofac, yL, k, hpPos, heq1)
		fmt.Fprintf(&sb, "      have %s : %s ∣ %d * %s ^ %d := ⟨%s ^ %d * %s ^ %d, by rw [← %s]; apply Int.ofNat.inj; grind⟩\n",
			hpDvdMyk, pExpr, m.concreteCofac, yL, k, pExpr, kr-1, xq, k, heq2)
		fmt.Fprintf(&sb, "      have %s : %s ∣ %s ^ %d := by\n", hpDvdYk, pExpr, yL, k)
		fmt.Fprintf(&sb, "        rcases %s %d (%s ^ %d) %s with %s | %s\n", hpDvdMul, m.concreteCofac, yL, k, hpDvdMyk, hbad, hok)
		fmt.Fprintf(&sb, "        · have %s := Nat.mod_eq_zero_of_dvd %s\n", hmod, hbad)
		sb.WriteString("          omega\n")
		fmt.Fprintf(&sb, "        · exact %s\n", hok)
		fmt.Fprintf(&sb, "      obtain ⟨%s, %s⟩ := %s %d %s %s\n", yq, hyq, hpDvdPow, k, yL, hpDvdYk)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d * %s ^ %d = %s ^ %d * (%s ^ %d * (%d * %s ^ %d)) := by\n",
			heq3, pExpr, kr, xq, k, pExpr, kr, pExpr, r, m.concreteCofac, yq, k)
		fmt.Fprintf(&sb, "        have %s : %d * %s ^ %d = %s ^ %d * (%s ^ %d * (%d * %s ^ %d)) := by\n",
			hstep, m.concreteCofac, yL, k, pExpr, kr, pExpr, r, m.concreteCofac, yq, k)
		fmt.Fprintf(&sb, "          rw [%s, Nat.mul_pow]\n", hyq)
		sb.WriteString("          apply Int.ofNat.inj\n")
		sb.WriteString("          grind\n")
		fmt.Fprintf(&sb, "        exact %s.trans %s\n", heq2, hstep)
		fmt.Fprintf(&sb, "      have %s : %s ^ %d = %s ^ %d * (%d * %s ^ %d) := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos %s) %s\n",
			heq4, xq, k, pExpr, r, m.concreteCofac, yq, k, hpPos, heq3)
	}

	fmt.Fprintf(&sb, "      have %s : 2 * %s ≤ %s := by rw [%s]; exact Nat.mul_le_mul_right %s %s\n", hxGe, xq, xL, hxq, xq, hp2)
	fmt.Fprintf(&sb, "      have %s : 2 * %s ≤ %s := by rw [%s]; exact Nat.mul_le_mul_right %s %s\n", hyGe, yq, yL, hyq, yq, hp2)
	fmt.Fprintf(&sb, "      have %s : %s + %s ≤ %s := by omega\n", hsub, xq, yq, mL)
	fmt.Fprintf(&sb, "      have ⟨%s, %s⟩ := %s %s %s %s %s\n", hxq0, hyq0, ihL, xq, yq, hsub, heq4)
	fmt.Fprintf(&sb, "      exact ⟨by simp only [%s, %s, Nat.mul_zero], by simp only [%s, %s, Nat.mul_zero]⟩\n",
		hxq, hxq0, hyq, hyq0)

	hcanon := freshLocalName("_hcanon", used)
	heqi := freshLocalName("_heqi", used)
	hzero := freshLocalName("_hzero", used)

	fmt.Fprintf(&sb, "have %s : %s ^ %d = %s := by\n", hcanon, m.aVar, k, rhsPat(m.bVar))
	sb.WriteString("  apply Int.ofNat.inj\n")
	fmt.Fprintf(&sb, "  have %s := congrArg Int.ofNat %s\n", heqi, eqHypName)
	sb.WriteString("  grind\n")
	fmt.Fprintf(&sb, "have %s : %s = 0 ∧ %s = 0 := %s (%s + %s) %s %s (Nat.le_refl (%s + %s)) %s\n",
		hzero, m.aVar, m.bVar, hdesc, m.aVar, m.bVar, m.aVar, m.bVar, m.aVar, m.bVar, hcanon)

	if andGoal {
		sb.WriteString("refine ⟨by omega, by omega⟩")
	} else {
		sb.WriteString("omega")
	}
	return sb.String()
}

// ============================================================================
// Shared cmExpr -> Polynomial & Substitution Helpers (for Engines 4, 5, 6)
// ============================================================================

func gcdFlattenCMHyps(hyps []cmProp, used map[string]bool) (introNames []string, rcasesLines []string, flat []gcdCMHyp) {
	var rec func(name string, p cmProp)
	rec = func(name string, p cmProp) {
		if a, ok := p.(cmAnd); ok {
			ln := freshLocalName(name+"_l", used)
			rn := freshLocalName(name+"_r", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, ln, rn))
			rec(ln, a.Left)
			rec(rn, a.Right)
			return
		}
		flat = append(flat, gcdCMHyp{name: name, prop: p})
	}
	for i, h := range hyps {
		hn := freshLocalName(fmt.Sprintf("_gh%d", i), used)
		introNames = append(introNames, hn)
		rec(hn, h)
	}
	return introNames, rcasesLines, flat
}

type gcdCMHyp struct {
	name string
	prop cmProp
}

func gcdAllBindersNat(binders []cmBinder) ([]string, bool) {
	if len(binders) == 0 || len(binders) > 6 {
		return nil, false
	}
	names := make([]string, len(binders))
	for i, b := range binders {
		if cmStripOuterParens(b.Type) != "Nat" {
			return nil, false
		}
		names[i] = b.Name
	}
	return names, true
}

func gcdCMExprToRatPoly(e cmExpr, vars []string, maxExp int) (*ratPoly, bool) {
	vIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		vIdx[v] = i
	}
	var conv func(x cmExpr) (*ratPoly, bool)
	conv = func(x cmExpr) (*ratPoly, bool) {
		switch n := x.(type) {
		case cmIntLit:
			if n.Val.Sign() < 0 {
				return nil, false
			}
			return newRatPolyConst(vars, new(big.Rat).SetInt(n.Val)), true
		case cmVar:
			idx, ok := vIdx[n.Name]
			if !ok {
				return nil, false
			}
			out := newRatPoly(vars)
			exps := make([]int, len(vars))
			exps[idx] = 1
			out.setExp(exps, big.NewRat(1, 1))
			return out, true
		case cmBin:
			switch n.Op {
			case "+":
				l, ok1 := conv(n.Left)
				r, ok2 := conv(n.Right)
				if !ok1 || !ok2 {
					return nil, false
				}
				return l.add(r), true
			case "*":
				l, ok1 := conv(n.Left)
				r, ok2 := conv(n.Right)
				if !ok1 || !ok2 {
					return nil, false
				}
				return l.mul(r), true
			case "^":
				el, okE := n.Right.(cmIntLit)
				if !okE || !el.valIntOK(maxExp) {
					return nil, false
				}
				exp := int(el.Val.Int64())
				b, okB := conv(n.Left)
				if !okB {
					return nil, false
				}
				res := newRatPolyConst(vars, big.NewRat(1, 1))
				for i := 0; i < exp; i++ {
					res = res.mul(b)
				}
				return res, true
			}
		}
		return nil, false
	}
	return conv(e)
}

func (l cmIntLit) valIntOK(maxVal int) bool {
	return l.Val != nil && l.Val.IsInt64() && l.Val.Sign() >= 0 && l.Val.Int64() <= int64(maxVal)
}

func gcdCMExprToCMPolyWithGCD(e cmExpr, vars []string, gcdA, gcdB, gcdVar string, swapped *bool) (*cmPoly, bool) {
	vIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		vIdx[v] = i
	}
	var conv func(x cmExpr) (*cmPoly, bool)
	conv = func(x cmExpr) (*cmPoly, bool) {
		switch n := x.(type) {
		case cmIntLit:
			if n.Val.Sign() < 0 {
				return nil, false
			}
			out := newCMPoly(vars)
			out.addTerm(make([]int, len(vars)), n.Val)
			return out, true
		case cmVar:
			idx, ok := vIdx[n.Name]
			if !ok {
				return nil, false
			}
			out := newCMPoly(vars)
			exps := make([]int, len(vars))
			exps[idx] = 1
			out.addTerm(exps, big.NewInt(1))
			return out, true
		case cmCall:
			if gcdVar == "" || n.Fn != "Nat.gcd" || len(n.Args) != 2 {
				return nil, false
			}
			v0, ok0 := n.Args[0].(cmVar)
			v1, ok1 := n.Args[1].(cmVar)
			if !ok0 || !ok1 {
				return nil, false
			}
			if v0.Name == gcdA && v1.Name == gcdB {
				idx := vIdx[gcdVar]
				out := newCMPoly(vars)
				exps := make([]int, len(vars))
				exps[idx] = 1
				out.addTerm(exps, big.NewInt(1))
				return out, true
			}
			if v0.Name == gcdB && v1.Name == gcdA {
				if swapped != nil {
					*swapped = true
				}
				idx := vIdx[gcdVar]
				out := newCMPoly(vars)
				exps := make([]int, len(vars))
				exps[idx] = 1
				out.addTerm(exps, big.NewInt(1))
				return out, true
			}
			return nil, false
		case cmBin:
			switch n.Op {
			case "+":
				l, ok1 := conv(n.Left)
				r, ok2 := conv(n.Right)
				if !ok1 || !ok2 {
					return nil, false
				}
				return l.add(r), true
			case "*":
				l, ok1 := conv(n.Left)
				r, ok2 := conv(n.Right)
				if !ok1 || !ok2 {
					return nil, false
				}
				res := l.mul(r)
				if len(res.terms) > 256 {
					return nil, false
				}
				return res, true
			case "^":
				el, okE := n.Right.(cmIntLit)
				if !okE || !el.valIntOK(gcdDescentMaxPow) {
					return nil, false
				}
				b, okB := conv(n.Left)
				if !okB {
					return nil, false
				}
				return b.pow(int(el.Val.Int64()))
			}
		}
		return nil, false
	}
	return conv(e)
}

func gcdCMPolySubst(p *cmPoly, targetVars []string, subst map[string]*cmPoly) (*cmPoly, bool) {
	out := newCMPoly(targetVars)
	n := len(p.vars)
	for k, c := range p.terms {
		exps := cmParsePolyKey(k, n)
		term := newCMPoly(targetVars)
		term.addTerm(make([]int, len(targetVars)), c)
		for i, e := range exps {
			if e == 0 {
				continue
			}
			rep, ok := subst[p.vars[i]]
			if !ok {
				return nil, false
			}
			pw, okP := rep.pow(e)
			if !okP {
				return nil, false
			}
			term = term.mul(pw)
			if len(term.terms) > 256 {
				return nil, false
			}
		}
		out = out.add(term)
		if len(out.terms) > 256 {
			return nil, false
		}
	}
	return out, true
}

func gcdPolyToCMExpr(p *cmPoly) (cmExpr, bool) {
	if p.isZero() {
		return cmIntLit{Val: big.NewInt(0)}, true
	}
	keys := make([]string, 0, len(p.terms))
	for k := range p.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var sumExpr cmExpr
	for _, k := range keys {
		c := p.terms[k]
		if c.Sign() <= 0 {
			return nil, false
		}
		exps := cmParsePolyKey(k, len(p.vars))
		var factors []cmExpr
		if c.Cmp(big.NewInt(1)) != 0 {
			factors = append(factors, cmIntLit{Val: new(big.Int).Set(c)})
		}
		for i, e := range exps {
			if e <= 0 {
				continue
			}
			if e == 1 {
				factors = append(factors, cmVar{Name: p.vars[i]})
			} else {
				factors = append(factors, cmBin{Op: "^", Left: cmVar{Name: p.vars[i]}, Right: cmIntLit{Val: big.NewInt(int64(e))}})
			}
		}
		var term cmExpr
		if len(factors) == 0 {
			term = cmIntLit{Val: new(big.Int).Set(c)}
		} else {
			term = factors[0]
			for _, f := range factors[1:] {
				term = cmBin{Op: "*", Left: term, Right: f}
			}
		}
		if sumExpr == nil {
			sumExpr = term
		} else {
			sumExpr = cmBin{Op: "+", Left: sumExpr, Right: term}
		}
	}
	return sumExpr, true
}

func gcdCMExprHasCaret(e cmExpr) bool {
	switch n := e.(type) {
	case cmBin:
		if n.Op == "^" {
			return true
		}
		return gcdCMExprHasCaret(n.Left) || gcdCMExprHasCaret(n.Right)
	case cmCall:
		for _, a := range n.Args {
			if gcdCMExprHasCaret(a) {
				return true
			}
		}
	}
	return false
}

// ============================================================================
// Engine 4: General Coprime Invariance (`Nat.gcd a b = 1 → Nat.gcd A B = 1`)
// ============================================================================

type coprimeBaseHyp struct {
	x    cmExpr
	y    cmExpr
	term string // Lean proof term of type `Nat.Coprime x y`
}

func extractCoprimeProp(p cmProp) (a, b cmExpr, isPred bool, flipped bool, ok bool) {
	if pred, isP := p.(cmPred); isP && pred.Name == "Nat.Coprime" && len(pred.Args) == 2 {
		return pred.Args[0], pred.Args[1], true, false, true
	}
	if cmp, isC := p.(cmCmp); isC && cmp.Op == "=" {
		if call, okL := cmp.Left.(cmCall); okL && call.Fn == "Nat.gcd" && len(call.Args) == 2 {
			if lit, okR := cmp.Right.(cmIntLit); okR && lit.Val.Cmp(big.NewInt(1)) == 0 {
				return call.Args[0], call.Args[1], false, false, true
			}
		}
		if call, okR := cmp.Right.(cmCall); okR && call.Fn == "Nat.gcd" && len(call.Args) == 2 {
			if lit, okL := cmp.Left.(cmIntLit); okL && lit.Val.Cmp(big.NewInt(1)) == 0 {
				return call.Args[0], call.Args[1], false, true, true
			}
		}
	}
	return nil, nil, false, false, false
}

func synthCoprimeInvariance(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") && !strings.Contains(stmt, "Nat.Coprime") {
		return "", false
	}
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") {
		return "", false
	}
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return "", false
	}
	flat := cmFlatten(parsed)
	natVars, okNat := gcdAllBindersNat(flat.Binders)
	if !okNat || len(flat.Hyps) == 0 {
		return "", false
	}
	goalA, goalB, goalIsPred, goalFlipped, okGoal := extractCoprimeProp(flat.Goal)
	if !okGoal {
		return "", false
	}

	used := make(map[string]bool, len(natVars)+32)
	for _, v := range natVars {
		used[v] = true
	}
	introHyps, rcasesLines, flatHyps := gcdFlattenCMHyps(flat.Hyps, used)

	var baseHyps []coprimeBaseHyp
	for _, h := range flatHyps {
		hx, hy, isPred, flipped, okC := extractCoprimeProp(h.prop)
		if !okC {
			continue
		}
		term := h.name
		if !isPred {
			if flipped {
				term = fmt.Sprintf("(%s.symm : Nat.Coprime (%s) (%s))", h.name, cmRenderExpr(hx, nil), cmRenderExpr(hy, nil))
			} else {
				term = fmt.Sprintf("(%s : Nat.Coprime (%s) (%s))", h.name, cmRenderExpr(hx, nil), cmRenderExpr(hy, nil))
			}
		}
		baseHyps = append(baseHyps, coprimeBaseHyp{x: hx, y: hy, term: term})
	}
	if len(baseHyps) == 0 {
		return "", false
	}

	varIdx := make(map[string]int, len(natVars))
	for i, v := range natVars {
		varIdx[v] = i
	}

	// Recursive prover emitting a Lean tactic block proving `Nat.Coprime A B`.
	var proveCoprime func(A, B cmExpr, depth int) (string, bool)
	proveCoprime = func(A, B cmExpr, depth int) (string, bool) {
		if depth > 5 {
			return "", false
		}
		// 1. Direct match or symmetry against known coprime hypotheses.
		for _, bh := range baseHyps {
			if cmExprEqual(A, bh.x) && cmExprEqual(B, bh.y) {
				return "exact " + bh.term, true
			}
			if cmExprEqual(A, bh.y) && cmExprEqual(B, bh.x) {
				return fmt.Sprintf("exact Nat.Coprime.symm %s", bh.term), true
			}
		}
		// 2. Coprime with 1.
		if lit, ok := A.(cmIntLit); ok && lit.Val.Cmp(big.NewInt(1)) == 0 {
			return "change Nat.gcd 1 _ = 1\nexact Nat.gcd_one_left _", true
		}
		if lit, ok := B.(cmIntLit); ok && lit.Val.Cmp(big.NewInt(1)) == 0 {
			return "change Nat.gcd _ 1 = 1\nexact Nat.gcd_one_right _", true
		}
		// 3. Multiplicative split on right: `Coprime A (B1 * B2)`.
		if bin, ok := B.(cmBin); ok && bin.Op == "*" {
			p1, ok1 := proveCoprime(A, bin.Left, depth+1)
			if ok1 {
				p2, ok2 := proveCoprime(A, bin.Right, depth+1)
				if ok2 {
					h1 := freshLocalName("_hc1", used)
					h2 := freshLocalName("_hc2", used)
					var sb strings.Builder
					fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", h1, cmRenderExpr(A, nil), cmRenderExpr(bin.Left, nil), indentBlock(p1, "  "))
					fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", h2, cmRenderExpr(A, nil), cmRenderExpr(bin.Right, nil), indentBlock(p2, "  "))
					fmt.Fprintf(&sb, "exact Nat.Coprime.mul_right %s %s", h1, h2)
					return sb.String(), true
				}
			}
		}
		// 4. Multiplicative split on left: `Coprime (A1 * A2) B`.
		if bin, ok := A.(cmBin); ok && bin.Op == "*" {
			p1, ok1 := proveCoprime(bin.Left, B, depth+1)
			if ok1 {
				p2, ok2 := proveCoprime(bin.Right, B, depth+1)
				if ok2 {
					h1 := freshLocalName("_hc1", used)
					h2 := freshLocalName("_hc2", used)
					var sb strings.Builder
					fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", h1, cmRenderExpr(bin.Left, nil), cmRenderExpr(B, nil), indentBlock(p1, "  "))
					fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", h2, cmRenderExpr(bin.Right, nil), cmRenderExpr(B, nil), indentBlock(p2, "  "))
					fmt.Fprintf(&sb, "exact Nat.Coprime.mul_left %s %s", h1, h2)
					return sb.String(), true
				}
			}
		}
		// 5. Power lifting: `Coprime (A0 ^ m) (B0 ^ n)` / `Coprime (A0 ^ m) B` / `Coprime A (B0 ^ n)`.
		aBase, aExp, aIsPow := A, 1, false
		if bin, ok := A.(cmBin); ok && bin.Op == "^" {
			if el, okE := bin.Right.(cmIntLit); okE && el.valIntOK(gcdDescentMaxPow) && el.Val.Sign() > 0 {
				aBase, aExp, aIsPow = bin.Left, int(el.Val.Int64()), true
			}
		}
		bBase, bExp, bIsPow := B, 1, false
		if bin, ok := B.(cmBin); ok && bin.Op == "^" {
			if el, okE := bin.Right.(cmIntLit); okE && el.valIntOK(gcdDescentMaxPow) && el.Val.Sign() > 0 {
				bBase, bExp, bIsPow = bin.Left, int(el.Val.Int64()), true
			}
		}
		if aIsPow || bIsPow {
			pBase, okB := proveCoprime(aBase, bBase, depth+1)
			if okB {
				hb := freshLocalName("_hcb", used)
				hp := freshLocalName("_hcp", used)
				var sb strings.Builder
				fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", hb, cmRenderExpr(aBase, nil), cmRenderExpr(bBase, nil), indentBlock(pBase, "  "))
				fmt.Fprintf(&sb, "have %s := Nat.Coprime.pow %d %d %s\n", hp, aExp, bExp, hb)
				if aExp == 1 || bExp == 1 {
					sb.WriteString("simpa only [Nat.pow_one] using " + hp)
				} else {
					sb.WriteString("exact " + hp)
				}
				return sb.String(), true
			}
		}

		// 6. Unimodular 2x2 linear invariance against any coprime variable pair `(x, y)`.
		pA, okA := gcdCMExprToRatPoly(A, natVars, gcdDescentMaxPow)
		pB, okB := gcdCMExprToRatPoly(B, natVars, gcdDescentMaxPow)
		if okA && okB {
			atomA := gcdDescentWrapAtom(cmRenderExpr(A, nil))
			atomB := gcdDescentWrapAtom(cmRenderExpr(B, nil))
			if !gcdCMExprHasCaret(A) && !gcdCMExprHasCaret(B) {
				for _, bh := range baseHyps {
					vx, okX := bh.x.(cmVar)
					vy, okY := bh.y.(cmVar)
					if !okX || !okY || vx.Name == vy.Name {
						continue
					}
					ix, okIX := varIdx[vx.Name]
					iy, okIY := varIdx[vy.Name]
					if !okIX || !okIY {
						continue
					}
					if uniBlock, okU := buildUnimodularBlock(pA, pB, ix, iy, vx.Name, vy.Name, atomA, atomB, used); okU {
						hg := freshLocalName("_hgu", used)
						var sb strings.Builder
						sb.WriteString("change Nat.gcd " + atomA + " " + atomB + " = 1\n")
						fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s = Nat.gcd %s %s := by\n%s\n", hg, atomA, atomB, vx.Name, vy.Name, indentBlock(uniBlock, "  "))
						fmt.Fprintf(&sb, "exact %s.trans (Nat.Coprime.gcd_eq_one %s)", hg, bh.term)
						return sb.String(), true
					}
				}
			}

			// 7. Polynomial shift modulo a single variable: `A = Q * v + R` (when B = v) or symmetric.
			tryPolyModVar := func(polyExpr cmExpr, vName string, polyOnLeft bool) (string, bool) {
				cmP, okP := gcdCMExprToCMPolyWithGCD(polyExpr, natVars, "", "", "", nil)
				if !okP || cmP.isZero() || !cmP.allNonNeg() {
					return "", false
				}
				vI, okV := varIdx[vName]
				if !okV {
					return "", false
				}
				qPoly := newCMPoly(natVars)
				rPoly := newCMPoly(natVars)
				nv := len(natVars)
				for k, c := range cmP.terms {
					exps := cmParsePolyKey(k, nv)
					if exps[vI] >= 1 {
						ne := make([]int, nv)
						copy(ne, exps)
						ne[vI]--
						qPoly.addTerm(ne, c)
					} else {
						rPoly.addTerm(exps, c)
					}
				}
				if qPoly.isZero() || rPoly.isZero() {
					return "", false
				}
				rExpr, okRE := gcdPolyToCMExpr(rPoly)
				qExpr, okQE := gcdPolyToCMExpr(qPoly)
				if !okRE || !okQE {
					return "", false
				}
				var subProof string
				var okSub bool
				if polyOnLeft {
					subProof, okSub = proveCoprime(rExpr, cmVar{Name: vName}, depth+1)
				} else {
					subProof, okSub = proveCoprime(cmVar{Name: vName}, rExpr, depth+1)
				}
				if !okSub {
					return "", false
				}
				pAtom := gcdDescentWrapAtom(cmRenderExpr(polyExpr, nil))
				qAtom := gcdDescentWrapAtom(cmRenderExpr(qExpr, nil))
				rAtom := gcdDescentWrapAtom(cmRenderExpr(rExpr, nil))

				heq := freshLocalName("_heq_sh", used)
				hsub := freshLocalName("_hsub_c", used)
				hL := freshLocalName("_hdL", used)
				hR := freshLocalName("_hdR", used)
				h1 := freshLocalName("_hd1", used)
				h2 := freshLocalName("_hd2", used)
				h3 := freshLocalName("_hd3", used)
				h4 := freshLocalName("_hd4", used)
				h5 := freshLocalName("_hd5", used)

				var sb strings.Builder
				if polyOnLeft {
					fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) %s := by\n%s\n", hsub, rAtom, vName, indentBlock(subProof, "  "))
					fmt.Fprintf(&sb, "change Nat.gcd %s %s = 1\n", pAtom, vName)
					fmt.Fprintf(&sb, "have %s : %s = %s * %s + %s := by apply Int.ofNat.inj; grind\n", heq, pAtom, qAtom, vName, rAtom)
					// Nat.gcd P v ∣ Nat.gcd R v
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)\n",
						h1, pAtom, vName, qAtom, vName, pAtom, vName, vName, qAtom)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s + %s := Eq.mp (congrArg (Nat.gcd %s %s ∣ ·) %s) (Nat.gcd_dvd_left %s %s)\n",
						h2, pAtom, vName, qAtom, vName, rAtom, pAtom, vName, heq, pAtom, vName)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", h3, pAtom, vName, rAtom, h1, h2)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ Nat.gcd %s %s := Nat.dvd_gcd %s (Nat.gcd_dvd_right %s %s)\n",
						hL, pAtom, vName, rAtom, vName, h3, pAtom, vName)
					// Nat.gcd R v ∣ Nat.gcd P v
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s + %s := Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_right %s %s) (Nat.dvd_mul_left %s %s)) (Nat.gcd_dvd_left %s %s)\n",
						h4, rAtom, vName, qAtom, vName, rAtom, rAtom, vName, vName, qAtom, rAtom, vName)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s := Eq.mp (congrArg (Nat.gcd %s %s ∣ ·) %s.symm) %s\n",
						h5, rAtom, vName, pAtom, rAtom, vName, heq, h4)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ Nat.gcd %s %s := Nat.dvd_gcd %s (Nat.gcd_dvd_right %s %s)\n",
						hR, rAtom, vName, pAtom, vName, h5, rAtom, vName)
					fmt.Fprintf(&sb, "exact (Nat.dvd_antisymm %s %s).trans %s.gcd_eq_one", hL, hR, hsub)
				} else {
					fmt.Fprintf(&sb, "have %s : Nat.Coprime %s (%s) := by\n%s\n", hsub, vName, rAtom, indentBlock(subProof, "  "))
					fmt.Fprintf(&sb, "change Nat.gcd %s %s = 1\n", vName, pAtom)
					fmt.Fprintf(&sb, "have %s : %s = %s * %s + %s := by apply Int.ofNat.inj; grind\n", heq, pAtom, qAtom, vName, rAtom)
					// Nat.gcd v P ∣ Nat.gcd v R
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s := Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)\n",
						h1, vName, pAtom, qAtom, vName, vName, pAtom, vName, qAtom)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s + %s := Eq.mp (congrArg (Nat.gcd %s %s ∣ ·) %s) (Nat.gcd_dvd_right %s %s)\n",
						h2, vName, pAtom, qAtom, vName, rAtom, vName, pAtom, heq, vName, pAtom)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s := (Nat.dvd_add_right %s).mp %s\n", h3, vName, pAtom, rAtom, h1, h2)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ Nat.gcd %s %s := Nat.dvd_gcd (Nat.gcd_dvd_left %s %s) %s\n",
						hL, vName, pAtom, vName, rAtom, vName, pAtom, h3)
					// Nat.gcd v R ∣ Nat.gcd v P
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s * %s + %s := Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left %s %s) (Nat.dvd_mul_left %s %s)) (Nat.gcd_dvd_right %s %s)\n",
						h4, vName, rAtom, qAtom, vName, rAtom, vName, rAtom, vName, qAtom, vName, rAtom)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s := Eq.mp (congrArg (Nat.gcd %s %s ∣ ·) %s.symm) %s\n",
						h5, vName, rAtom, pAtom, vName, rAtom, heq, h4)
					fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ Nat.gcd %s %s := Nat.dvd_gcd (Nat.gcd_dvd_left %s %s) %s\n",
						hR, vName, rAtom, vName, pAtom, vName, rAtom, h5)
					fmt.Fprintf(&sb, "exact (Nat.dvd_antisymm %s %s).trans %s.gcd_eq_one", hL, hR, hsub)
				}
				return sb.String(), true
			}

			if vb, ok := B.(cmVar); ok {
				if out, ok := tryPolyModVar(A, vb.Name, true); ok {
					return out, true
				}
			}
			if va, ok := A.(cmVar); ok {
				if out, ok := tryPolyModVar(B, va.Name, false); ok {
					return out, true
				}
			}
		}

		return "", false
	}

	proofBody, okP := proveCoprime(goalA, goalB, 0)
	if !okP {
		return "", false
	}

	var sb strings.Builder
	allIntros := append(append([]string{}, natVars...), introHyps...)
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(allIntros, " "))
	for _, rc := range rcasesLines {
		sb.WriteString(rc + "\n")
	}
	if goalIsPred {
		sb.WriteString(proofBody)
	} else {
		hcMain := freshLocalName("_hcop_main", used)
		fmt.Fprintf(&sb, "have %s : Nat.Coprime (%s) (%s) := by\n%s\n", hcMain, cmRenderExpr(goalA, nil), cmRenderExpr(goalB, nil), indentBlock(proofBody, "  "))
		if goalFlipped {
			fmt.Fprintf(&sb, "exact %s.gcd_eq_one.symm", hcMain)
		} else {
			fmt.Fprintf(&sb, "exact %s.gcd_eq_one", hcMain)
		}
	}
	return sb.String(), true
}

// ============================================================================
// Engine 5: General `d = Nat.gcd a b` Factoring for Homogeneous Inequalities
// ============================================================================

func collectGCDPairsInCMExpr(e cmExpr, pairs map[[2]string]bool) bool {
	switch n := e.(type) {
	case cmIntLit, cmVar:
		return true
	case cmBin:
		if n.Op != "+" && n.Op != "*" && n.Op != "^" {
			return false
		}
		return collectGCDPairsInCMExpr(n.Left, pairs) && collectGCDPairsInCMExpr(n.Right, pairs)
	case cmCall:
		if n.Fn != "Nat.gcd" || len(n.Args) != 2 {
			return false
		}
		v0, ok0 := n.Args[0].(cmVar)
		v1, ok1 := n.Args[1].(cmVar)
		if !ok0 || !ok1 || v0.Name == v1.Name {
			return false
		}
		a, b := v0.Name, v1.Name
		if b < a {
			a, b = b, a
		}
		pairs[[2]string{a, b}] = true
		return true
	default:
		return false
	}
}

func cmReplaceGCDWithVar(e cmExpr, gcdA, gcdB, dVar string) cmExpr {
	switch n := e.(type) {
	case cmCall:
		if n.Fn == "Nat.gcd" && len(n.Args) == 2 {
			v0, ok0 := n.Args[0].(cmVar)
			v1, ok1 := n.Args[1].(cmVar)
			if ok0 && ok1 && ((v0.Name == gcdA && v1.Name == gcdB) || (v0.Name == gcdB && v1.Name == gcdA)) {
				return cmVar{Name: dVar}
			}
		}
		return n
	case cmBin:
		return cmBin{Op: n.Op, Left: cmReplaceGCDWithVar(n.Left, gcdA, gcdB, dVar), Right: cmReplaceGCDWithVar(n.Right, gcdA, gcdB, dVar)}
	default:
		return e
	}
}

func synthGCDFactorBound(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") {
		return "", false
	}
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") {
		return "", false
	}
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return "", false
	}
	flat := cmFlatten(parsed)
	natVars, okNat := gcdAllBindersNat(flat.Binders)
	if !okNat || len(natVars) < 2 {
		return "", false
	}
	cmp, isCmp := flat.Goal.(cmCmp)
	if !isCmp {
		return "", false
	}
	var loExpr, hiExpr cmExpr
	strict := false
	switch cmp.Op {
	case "≤":
		loExpr, hiExpr = cmp.Left, cmp.Right
	case "≥":
		loExpr, hiExpr = cmp.Right, cmp.Left
	case "<":
		loExpr, hiExpr, strict = cmp.Left, cmp.Right, true
	case ">":
		loExpr, hiExpr, strict = cmp.Right, cmp.Left, true
	default:
		return "", false
	}

	pairs := make(map[[2]string]bool)
	if !collectGCDPairsInCMExpr(loExpr, pairs) || !collectGCDPairsInCMExpr(hiExpr, pairs) || len(pairs) != 1 {
		return "", false
	}
	var aVar, bVar string
	for pr := range pairs {
		aVar, bVar = pr[0], pr[1]
	}

	used := make(map[string]bool, len(natVars)+32)
	for _, v := range natVars {
		used[v] = true
	}
	introHyps, rcasesLines, flatHyps := gcdFlattenCMHyps(flat.Hyps, used)

	// Extract positivity and order constraints on (aVar, bVar).
	aPos, bPos := false, false
	rel := "none" // "ne", "lt", "gt", "le", "ge"
	var neHypName string
	for _, h := range flatHyps {
		if hc, ok := h.prop.(cmCmp); ok {
			if pv, okP := cmPositiveBoundedVar(hc); okP {
				if pv == aVar {
					aPos = true
				} else if pv == bVar {
					bPos = true
				}
			}
			va, okL := hc.Left.(cmVar)
			vb, okR := hc.Right.(cmVar)
			if okL && okR {
				if va.Name == aVar && vb.Name == bVar {
					switch hc.Op {
					case "≠":
						if rel == "none" {
							rel, neHypName = "ne", h.name
						}
					case "<":
						rel = "lt"
					case ">":
						rel = "gt"
					case "≤":
						if rel == "none" {
							rel = "le"
						}
					case "≥":
						if rel == "none" {
							rel = "ge"
						}
					}
				} else if va.Name == bVar && vb.Name == aVar {
					switch hc.Op {
					case "≠":
						if rel == "none" {
							rel, neHypName = "ne", h.name
						}
					case "<":
						rel = "gt"
					case ">":
						rel = "lt"
					case "≤":
						if rel == "none" {
							rel = "ge"
						}
					case "≥":
						if rel == "none" {
							rel = "le"
						}
					}
				}
			}
		} else if np, isNot := h.prop.(cmNot); isNot {
			if hc, ok := np.Sub.(cmCmp); ok && hc.Op == "=" {
				va, okL := hc.Left.(cmVar)
				vb, okR := hc.Right.(cmVar)
				if okL && okR && ((va.Name == aVar && vb.Name == bVar) || (va.Name == bVar && vb.Name == aVar)) {
					if rel == "none" {
						rel, neHypName = "ne", h.name
					}
				}
			}
		}
	}
	if rel == "lt" {
		bPos = true
	} else if rel == "gt" {
		aPos = true
	}
	dPos := aPos || bPos || rel == "ne" || rel == "lt" || rel == "gt"

	dVar := freshLocalName("_d", used)
	xVar := freshLocalName("_x", used)
	yVar := freshLocalName("_y", used)
	hxName := freshLocalName("_hx", used)
	hyName := freshLocalName("_hy", used)

	extVars := append(append([]string{}, natVars...), dVar)
	swapped := false
	loPoly, okL := gcdCMExprToCMPolyWithGCD(loExpr, extVars, aVar, bVar, dVar, &swapped)
	hiPoly, okH := gcdCMExprToCMPolyWithGCD(hiExpr, extVars, aVar, bVar, dVar, &swapped)
	if !okL || !okH {
		return "", false
	}

	gapPoly := hiPoly.sub(loPoly)
	if strict {
		oneP := newCMPoly(extVars)
		oneP.addTerm(make([]int, len(extVars)), big.NewInt(1))
		gapPoly = gapPoly.sub(oneP)
	}

	// Substitute a = d * x, b = d * y into gapPoly over [otherVars..., d, x, y].
	var otherVars []string
	for _, v := range natVars {
		if v != aVar && v != bVar {
			otherVars = append(otherVars, v)
		}
	}
	factVars := append(append([]string{}, otherVars...), dVar, xVar, yVar)
	makeVarPoly := func(vars []string, name string) *cmPoly {
		p := newCMPoly(vars)
		exps := make([]int, len(vars))
		for i, v := range vars {
			if v == name {
				exps[i] = 1
			}
		}
		p.addTerm(exps, big.NewInt(1))
		return p
	}
	makeConstPoly := func(vars []string, val int64) *cmPoly {
		p := newCMPoly(vars)
		p.addTerm(make([]int, len(vars)), big.NewInt(val))
		return p
	}

	sub1 := make(map[string]*cmPoly, len(extVars))
	for _, v := range otherVars {
		sub1[v] = makeVarPoly(factVars, v)
	}
	sub1[dVar] = makeVarPoly(factVars, dVar)
	sub1[aVar] = makeVarPoly(factVars, dVar).mul(makeVarPoly(factVars, xVar))
	sub1[bVar] = makeVarPoly(factVars, dVar).mul(makeVarPoly(factVars, yVar))
	factGap, okS1 := gcdCMPolySubst(gapPoly, factVars, sub1)
	if !okS1 {
		return "", false
	}

	xMin := int64(0)
	if aPos {
		xMin = 1
	}
	yMin := int64(0)
	if bPos {
		yMin = 1
	}

	type branchSpec struct {
		mode    string // "indep", "x_lt_y", "y_lt_x", "x_le_y", "y_le_x"
		shiftD  bool
		remPoly *cmPoly
		remVars []string
		tVar    string
		uVar    string
		sVar    string
	}

	evalBranch := func(mode string, shiftD bool) (branchSpec, bool) {
		tV := "_t_chk"
		uV := "_u_chk"
		sV := "_s_chk"
		var bVars []string
		bVars = append(bVars, otherVars...)
		if shiftD {
			bVars = append(bVars, sV)
		} else {
			bVars = append(bVars, dVar)
		}
		bVars = append(bVars, tV, uV)

		sub := make(map[string]*cmPoly, len(factVars))
		for _, v := range otherVars {
			sub[v] = makeVarPoly(bVars, v)
		}
		if shiftD {
			sub[dVar] = makeConstPoly(bVars, 1).add(makeVarPoly(bVars, sV))
		} else {
			sub[dVar] = makeVarPoly(bVars, dVar)
		}
		switch mode {
		case "indep":
			sub[xVar] = makeConstPoly(bVars, xMin).add(makeVarPoly(bVars, tV))
			sub[yVar] = makeConstPoly(bVars, yMin).add(makeVarPoly(bVars, uV))
		case "x_lt_y":
			px := makeConstPoly(bVars, xMin).add(makeVarPoly(bVars, tV))
			sub[xVar] = px
			sub[yVar] = px.add(makeConstPoly(bVars, 1)).add(makeVarPoly(bVars, uV))
		case "y_lt_x":
			py := makeConstPoly(bVars, yMin).add(makeVarPoly(bVars, tV))
			sub[yVar] = py
			sub[xVar] = py.add(makeConstPoly(bVars, 1)).add(makeVarPoly(bVars, uV))
		case "x_le_y":
			px := makeConstPoly(bVars, xMin).add(makeVarPoly(bVars, tV))
			sub[xVar] = px
			sub[yVar] = px.add(makeVarPoly(bVars, uV))
		case "y_le_x":
			py := makeConstPoly(bVars, yMin).add(makeVarPoly(bVars, tV))
			sub[yVar] = py
			sub[xVar] = py.add(makeVarPoly(bVars, uV))
		default:
			return branchSpec{}, false
		}
		res, ok := gcdCMPolySubst(factGap, bVars, sub)
		if !ok || !res.allNonNeg() {
			return branchSpec{}, false
		}
		return branchSpec{mode: mode, shiftD: shiftD, remPoly: res, remVars: bVars}, true
	}

	var plans []branchSpec
	splitKind := "" // "", "ne", "le_ge"
	tryShiftOpts := []bool{false}
	if dPos {
		tryShiftOpts = append(tryShiftOpts, true)
	}

	foundPlan := false
	for _, shiftD := range tryShiftOpts {
		switch rel {
		case "lt":
			if b, ok := evalBranch("x_lt_y", shiftD); ok {
				plans = []branchSpec{b}
				foundPlan = true
			}
		case "gt":
			if b, ok := evalBranch("y_lt_x", shiftD); ok {
				plans = []branchSpec{b}
				foundPlan = true
			}
		case "ne":
			b1, ok1 := evalBranch("x_lt_y", shiftD)
			b2, ok2 := evalBranch("y_lt_x", shiftD)
			if ok1 && ok2 {
				plans = []branchSpec{b1, b2}
				splitKind = "ne"
				foundPlan = true
			}
		case "le":
			if dPos {
				if b, ok := evalBranch("x_le_y", shiftD); ok {
					plans = []branchSpec{b}
					foundPlan = true
				}
			}
		case "ge":
			if dPos {
				if b, ok := evalBranch("y_le_x", shiftD); ok {
					plans = []branchSpec{b}
					foundPlan = true
				}
			}
		default:
			if b, ok := evalBranch("indep", shiftD); ok {
				plans = []branchSpec{b}
				foundPlan = true
			} else {
				b1, ok1 := evalBranch("x_le_y", shiftD)
				b2, ok2 := evalBranch("y_le_x", shiftD)
				if ok1 && ok2 {
					plans = []branchSpec{b1, b2}
					splitKind = "le_ge"
					foundPlan = true
				}
			}
		}
		if foundPlan {
			break
		}
	}
	if !foundPlan {
		return "", false
	}

	loStr := cmRenderExpr(cmReplaceGCDWithVar(loExpr, aVar, bVar, dVar), nil)
	hiStr := cmRenderExpr(cmReplaceGCDWithVar(hiExpr, aVar, bVar, dVar), nil)

	var sb strings.Builder
	allIntros := append(append([]string{}, natVars...), introHyps...)
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(allIntros, " "))
	for _, rc := range rcasesLines {
		sb.WriteString(rc + "\n")
	}
	if swapped {
		fmt.Fprintf(&sb, "simp only [Nat.gcd_comm %s %s]\n", bVar, aVar)
	}
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.gcd_dvd_left %s %s\n", xVar, hxName, aVar, bVar)
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.gcd_dvd_right %s %s\n", yVar, hyName, aVar, bVar)
	fmt.Fprintf(&sb, "generalize Nat.gcd %s %s = %s at %s %s ⊢\n", aVar, bVar, dVar, hxName, hyName)

	if aPos {
		hxp := freshLocalName("_hx_pos", used)
		fmt.Fprintf(&sb, "have %s : 0 < %s := Nat.pos_of_mul_pos_left (by rw [← %s]; omega)\n", hxp, xVar, hxName)
	}
	if bPos {
		hyp := freshLocalName("_hy_pos", used)
		fmt.Fprintf(&sb, "have %s : 0 < %s := Nat.pos_of_mul_pos_left (by rw [← %s]; omega)\n", hyp, yVar, hyName)
	}
	if dPos {
		hdp := freshLocalName("_hd_pos", used)
		if aPos {
			fmt.Fprintf(&sb, "have %s : 0 < %s := Nat.pos_of_mul_pos_right (by rw [← %s]; omega)\n", hdp, dVar, hxName)
		} else if bPos {
			fmt.Fprintf(&sb, "have %s : 0 < %s := Nat.pos_of_mul_pos_right (by rw [← %s]; omega)\n", hdp, dVar, hyName)
		} else {
			fmt.Fprintf(&sb, "have %s : 0 < %s := by rcases Nat.eq_zero_or_pos %s with _h0 | _hp; · simp only [_h0, Nat.zero_mul] at %s %s; omega; · exact _hp\n",
				hdp, dVar, dVar, hxName, hyName)
		}
	}

	var hRelName string
	switch rel {
	case "ne":
		hRelName = freshLocalName("_hxy_ne", used)
		fmt.Fprintf(&sb, "have %s : %s ≠ %s := by intro _h; apply %s; rw [%s, %s, _h]\n", hRelName, xVar, yVar, neHypName, hxName, hyName)
	case "lt":
		hRelName = freshLocalName("_hxy_lt", used)
		fmt.Fprintf(&sb, "have %s : %s < %s := Nat.lt_of_mul_lt_mul_left (by rw [← %s, ← %s]; omega)\n", hRelName, xVar, yVar, hxName, hyName)
	case "gt":
		hRelName = freshLocalName("_hxy_gt", used)
		fmt.Fprintf(&sb, "have %s : %s < %s := Nat.lt_of_mul_lt_mul_left (by rw [← %s, ← %s]; omega)\n", hRelName, yVar, xVar, hxName, hyName)
	case "le":
		if dPos {
			hRelName = freshLocalName("_hxy_le", used)
			fmt.Fprintf(&sb, "have %s : %s ≤ %s := Nat.le_of_mul_le_mul_left (by rw [← %s, ← %s]; omega) (by omega)\n", hRelName, xVar, yVar, hxName, hyName)
		}
	case "ge":
		if dPos {
			hRelName = freshLocalName("_hxy_ge", used)
			fmt.Fprintf(&sb, "have %s : %s ≤ %s := Nat.le_of_mul_le_mul_left (by rw [← %s, ← %s]; omega) (by omega)\n", hRelName, yVar, xVar, hxName, hyName)
		}
	}

	emitBranch := func(br branchSpec, indent string) {
		tV := freshLocalName("_t", used)
		uV := freshLocalName("_u", used)
		ht := freshLocalName("_ht", used)
		hu := freshLocalName("_hu", used)
		var sV, hs string
		var rws []string
		rws = append(rws, hxName, hyName)
		if br.shiftD {
			sV = freshLocalName("_s", used)
			hs = freshLocalName("_hs", used)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = 1 + %s := ⟨%s - 1, by omega⟩\n", indent, sV, hs, sV, dVar, sV, dVar)
			rws = append(rws, hs)
		}
		switch br.mode {
		case "indep":
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, tV, ht, tV, xVar, xMin, tV, xVar, xMin)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, uV, hu, uV, yVar, yMin, uV, yVar, yMin)
			rws = append(rws, ht, hu)
		case "x_lt_y":
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, tV, ht, tV, xVar, xMin, tV, xVar, xMin)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", indent, uV, hu, uV, yVar, xVar, uV, yVar, xVar)
			rws = append(rws, hu, ht)
		case "y_lt_x":
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, tV, ht, tV, yVar, yMin, tV, yVar, yMin)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", indent, uV, hu, uV, xVar, yVar, uV, xVar, yVar)
			rws = append(rws, hu, ht)
		case "x_le_y":
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, tV, ht, tV, xVar, xMin, tV, xVar, xMin)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s := ⟨%s - %s, by omega⟩\n", indent, uV, hu, uV, yVar, xVar, uV, yVar, xVar)
			rws = append(rws, hu, ht)
		case "y_le_x":
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n", indent, tV, ht, tV, yVar, yMin, tV, yVar, yMin)
			fmt.Fprintf(&sb, "%sobtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s := ⟨%s - %s, by omega⟩\n", indent, uV, hu, uV, xVar, yVar, uV, xVar, yVar)
			rws = append(rws, hu, ht)
		}

		// Map remVars ("_s_chk", "_t_chk", "_u_chk") to fresh local names.
		renderVars := make([]string, len(br.remVars))
		for i, rv := range br.remVars {
			switch rv {
			case "_s_chk":
				renderVars[i] = sV
			case "_t_chk":
				renderVars[i] = tV
			case "_u_chk":
				renderVars[i] = uV
			default:
				renderVars[i] = rv
			}
		}
		remStr := cmRenderPolyExpr(br.remPoly, renderVars, false)
		hgap := freshLocalName("_hgap", used)
		if strict {
			fmt.Fprintf(&sb, "%shave %s : %s = (%s) + 1 + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
				indent, hgap, hiStr, loStr, remStr, strings.Join(rws, ", "))
		} else {
			fmt.Fprintf(&sb, "%shave %s : %s = (%s) + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
				indent, hgap, hiStr, loStr, remStr, strings.Join(rws, ", "))
		}
		fmt.Fprintf(&sb, "%somega\n", indent)
	}

	switch splitKind {
	case "ne":
		hlt := freshLocalName("_hlt", used)
		hgt := freshLocalName("_hgt", used)
		fmt.Fprintf(&sb, "rcases Nat.lt_or_gt_of_ne %s with %s | %s\n", hRelName, hlt, hgt)
		sb.WriteString("·\n")
		emitBranch(plans[0], "  ")
		sb.WriteString("·\n")
		emitBranch(plans[1], "  ")
	case "le_ge":
		hle := freshLocalName("_hle", used)
		hge := freshLocalName("_hge", used)
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", xVar, yVar, hle, hge)
		sb.WriteString("·\n")
		emitBranch(plans[0], "  ")
		sb.WriteString("·\n")
		emitBranch(plans[1], "  ")
	default:
		emitBranch(plans[0], "")
	}
	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 6: Abstract Exponent-Alignment Linear-Combination Divisibility
// (IMO SL 2005 N1 & general Egyptian-fraction / aligned-exponent forms)
// ============================================================================

type expAlignHyp struct {
	hypName string
	base    int64
	shiftM  int64
	isModEq bool
}

type expAlignTerm struct {
	base   int64
	shiftK int64
	coeff  *big.Int
}

// parseVarSubConst parses `pVar - c` for a concrete positive integer `c`.
func parseVarSubConst(e cmExpr, pVar string) (int64, bool) {
	bin, ok := e.(cmBin)
	if !ok || bin.Op != "-" {
		return 0, false
	}
	v, okV := bin.Left.(cmVar)
	lit, okL := bin.Right.(cmIntLit)
	if !okV || !okL || v.Name != pVar || !lit.Val.IsInt64() || lit.Val.Int64() < 1 || lit.Val.Int64() > 12 {
		return 0, false
	}
	return lit.Val.Int64(), true
}

// parseBasePowSub parses `b ^ (pVar - shift)` for a concrete base `b >= 2`.
func parseBasePowSub(e cmExpr, pVar string) (base int64, shift int64, ok bool) {
	bin, okB := e.(cmBin)
	if !okB || bin.Op != "^" {
		return 0, 0, false
	}
	bl, okBL := bin.Left.(cmIntLit)
	if !okBL || !bl.Val.IsInt64() || bl.Val.Int64() < 2 || bl.Val.Int64() > 100000 {
		return 0, 0, false
	}
	sh, okS := parseVarSubConst(bin.Right, pVar)
	if !okS {
		return 0, 0, false
	}
	return bl.Val.Int64(), sh, true
}

func extractExpAlignLinear(e cmExpr, pVar string, scale *big.Int, terms *[]expAlignTerm, constTerm *big.Int) bool {
	if lit, ok := e.(cmIntLit); ok && lit.Val.Sign() >= 0 {
		constTerm.Add(constTerm, new(big.Int).Mul(scale, lit.Val))
		return true
	}
	if b, k, ok := parseBasePowSub(e, pVar); ok {
		*terms = append(*terms, expAlignTerm{base: b, shiftK: k, coeff: new(big.Int).Set(scale)})
		return true
	}
	if bin, ok := e.(cmBin); ok {
		switch bin.Op {
		case "+":
			return extractExpAlignLinear(bin.Left, pVar, scale, terms, constTerm) &&
				extractExpAlignLinear(bin.Right, pVar, scale, terms, constTerm)
		case "*":
			if lv, okL := cmEvalGroundExpr(bin.Left, "Nat", nil, nil, nil); okL && lv.Sign() >= 0 {
				return extractExpAlignLinear(bin.Right, pVar, new(big.Int).Mul(scale, lv), terms, constTerm)
			}
			if rv, okR := cmEvalGroundExpr(bin.Right, "Nat", nil, nil, nil); okR && rv.Sign() >= 0 {
				return extractExpAlignLinear(bin.Left, pVar, new(big.Int).Mul(scale, rv), terms, constTerm)
			}
		}
	}
	return false
}

func synthExponentAlignmentDiv(stmt string) (string, bool) {
	if !strings.Contains(stmt, "^") || !strings.Contains(stmt, "-") {
		return "", false
	}
	if !strings.Contains(stmt, "∣") && !strings.Contains(stmt, "%") {
		return "", false
	}
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") {
		return "", false
	}
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return "", false
	}
	flat := cmFlatten(parsed)
	natVars, okNat := gcdAllBindersNat(flat.Binders)
	if !okNat || len(flat.Hyps) == 0 {
		return "", false
	}

	// Parse goal `p ∣ (E - C)` or `(E - C) % p = 0`.
	var pVar string
	var goalSub cmBin
	goalIsModEq := false
	goalFlipped := false
	cmpGoal, isCmp := flat.Goal.(cmCmp)
	if !isCmp {
		return "", false
	}
	switch cmpGoal.Op {
	case "∣":
		pv, okP := cmpGoal.Left.(cmVar)
		sb, okS := cmpGoal.Right.(cmBin)
		if !okP || !okS || sb.Op != "-" {
			return "", false
		}
		pVar, goalSub = pv.Name, sb
	case "=":
		tryMod := func(modSide, zeroSide cmExpr, flipped bool) bool {
			zl, okZ := zeroSide.(cmIntLit)
			if !okZ || zl.Val.Sign() != 0 {
				return false
			}
			mb, okM := modSide.(cmBin)
			if !okM || mb.Op != "%" {
				return false
			}
			pv, okP := mb.Right.(cmVar)
			sb, okS := mb.Left.(cmBin)
			if !okP || !okS || sb.Op != "-" {
				return false
			}
			pVar, goalSub, goalIsModEq, goalFlipped = pv.Name, sb, true, flipped
			return true
		}
		if !tryMod(cmpGoal.Left, cmpGoal.Right, false) && !tryMod(cmpGoal.Right, cmpGoal.Left, true) {
			return "", false
		}
	default:
		return "", false
	}

	subConst, okC := cmEvalGroundExpr(goalSub.Right, "Nat", nil, nil, nil)
	if !okC || subConst.Sign() <= 0 {
		return "", false
	}

	used := make(map[string]bool, len(natVars)+32)
	for _, v := range natVars {
		used[v] = true
	}
	introHyps, rcasesLines, flatHyps := gcdFlattenCMHyps(flat.Hyps, used)

	// Extract lower bound `pMin` on `pVar` and exponent-divisibility hypotheses `p ∣ (b ^ (p - m) - 1)`.
	pMin := int64(0)
	hypMap := make(map[int64][]expAlignHyp)
	for _, h := range flatHyps {
		if pred, ok := h.prop.(cmPred); ok && pred.Name == "NoetherPrime" && len(pred.Args) == 1 {
			if v, okV := pred.Args[0].(cmVar); okV && v.Name == pVar && pMin < 2 {
				pMin = 2
			}
			continue
		}
		hc, ok := h.prop.(cmCmp)
		if !ok {
			continue
		}
		switch hc.Op {
		case "≥":
			if v, okV := hc.Left.(cmVar); okV && v.Name == pVar {
				if l, okL := hc.Right.(cmIntLit); okL && l.Val.IsInt64() && l.Val.Int64() > pMin {
					pMin = l.Val.Int64()
				}
			}
		case "≤":
			if v, okV := hc.Right.(cmVar); okV && v.Name == pVar {
				if l, okL := hc.Left.(cmIntLit); okL && l.Val.IsInt64() && l.Val.Int64() > pMin {
					pMin = l.Val.Int64()
				}
			}
		case ">":
			if v, okV := hc.Left.(cmVar); okV && v.Name == pVar {
				if l, okL := hc.Right.(cmIntLit); okL && l.Val.IsInt64() && l.Val.Int64()+1 > pMin {
					pMin = l.Val.Int64() + 1
				}
			}
		case "<":
			if v, okV := hc.Right.(cmVar); okV && v.Name == pVar {
				if l, okL := hc.Left.(cmIntLit); okL && l.Val.IsInt64() && l.Val.Int64()+1 > pMin {
					pMin = l.Val.Int64() + 1
				}
			}
		case "∣":
			pv, okP := hc.Left.(cmVar)
			sb, okS := hc.Right.(cmBin)
			if !okP || pv.Name != pVar || !okS || sb.Op != "-" {
				continue
			}
			one, ok1 := sb.Right.(cmIntLit)
			if !ok1 || one.Val.Cmp(big.NewInt(1)) != 0 {
				continue
			}
			b, m, okBP := parseBasePowSub(sb.Left, pVar)
			if okBP {
				hypMap[b] = append(hypMap[b], expAlignHyp{hypName: h.name, base: b, shiftM: m, isModEq: false})
			}
		case "=":
			checkModHyp := func(modSide, zeroSide cmExpr) {
				zl, okZ := zeroSide.(cmIntLit)
				if !okZ || zl.Val.Sign() != 0 {
					return
				}
				mb, okM := modSide.(cmBin)
				if !okM || mb.Op != "%" {
					return
				}
				pv, okP := mb.Right.(cmVar)
				sb, okS := mb.Left.(cmBin)
				if !okP || pv.Name != pVar || !okS || sb.Op != "-" {
					return
				}
				one, ok1 := sb.Right.(cmIntLit)
				if !ok1 || one.Val.Cmp(big.NewInt(1)) != 0 {
					return
				}
				b, m, okBP := parseBasePowSub(sb.Left, pVar)
				if okBP {
					hypMap[b] = append(hypMap[b], expAlignHyp{hypName: h.name, base: b, shiftM: m, isModEq: true})
				}
			}
			checkModHyp(hc.Left, hc.Right)
			checkModHyp(hc.Right, hc.Left)
		}
	}

	var rawTerms []expAlignTerm
	constTerm := big.NewInt(0)
	if !extractExpAlignLinear(goalSub.Left, pVar, big.NewInt(1), &rawTerms, constTerm) || len(rawTerms) == 0 {
		return "", false
	}

	// Merge like `(base, shiftK)` terms deterministically.
	type bkKey struct {
		base   int64
		shiftK int64
	}
	merged := make(map[bkKey]*big.Int)
	var orderKeys []bkKey
	for _, rt := range rawTerms {
		k := bkKey{rt.base, rt.shiftK}
		if cur, exists := merged[k]; exists {
			cur.Add(cur, rt.coeff)
		} else {
			merged[k] = new(big.Int).Set(rt.coeff)
			orderKeys = append(orderKeys, k)
		}
	}

	type alignedPlan struct {
		base    int64
		shiftK  int64
		shiftM  int64
		delta   int64
		basePow *big.Int
		qCoeff  *big.Int
		hyp     expAlignHyp
	}
	var plans []alignedPlan
	sumQ := new(big.Int).Set(constTerm)

	for _, bk := range orderKeys {
		coeff := merged[bk]
		if coeff.Sign() <= 0 || bk.shiftK > pMin {
			return "", false
		}
		cands := hypMap[bk.base]
		matched := false
		for _, ch := range cands {
			if ch.shiftM >= bk.shiftK {
				continue
			}
			delta := bk.shiftK - ch.shiftM
			if delta < 1 || delta > 6 {
				continue
			}
			bPow := new(big.Int).Exp(big.NewInt(bk.base), big.NewInt(delta), nil)
			q, rem := new(big.Int).QuoRem(coeff, bPow, new(big.Int))
			if rem.Sign() != 0 || q.Sign() <= 0 {
				continue
			}
			plans = append(plans, alignedPlan{
				base:    bk.base,
				shiftK:  bk.shiftK,
				shiftM:  ch.shiftM,
				delta:   delta,
				basePow: bPow,
				qCoeff:  q,
				hyp:     ch,
			})
			sumQ.Add(sumQ, q)
			matched = true
			break
		}
		if !matched {
			return "", false
		}
	}

	// Exact algebraic identity guard: `constTerm + ∑ q_i == C`!
	if sumQ.Cmp(subConst) != 0 {
		return "", false
	}

	var sb strings.Builder
	allIntros := append(append([]string{}, natVars...), introHyps...)
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(allIntros, " "))
	for _, rc := range rcasesLines {
		sb.WriteString(rc + "\n")
	}

	// Emit exponent alignment equalities and `1 ≤ b ^ (p - m)` positivity bounds.
	var dvdSumExprs []string
	var dvdSumTerms []string
	for i, pl := range plans {
		hpow := freshLocalName(fmt.Sprintf("_hpow%d", i), used)
		he := freshLocalName(fmt.Sprintf("_he%d", i), used)
		hge := freshLocalName(fmt.Sprintf("_hge%d", i), used)
		if pl.delta == 1 {
			fmt.Fprintf(&sb, "have %s : %d ^ (%s - %d) = %d * %d ^ (%s - %d) := by\n",
				hpow, pl.base, pVar, pl.shiftM, pl.base, pl.base, pVar, pl.shiftK)
			fmt.Fprintf(&sb, "  have %s : %s - %d = (%s - %d) + 1 := by omega\n", he, pVar, pl.shiftM, pVar, pl.shiftK)
			fmt.Fprintf(&sb, "  rw [%s, Nat.pow_succ']\n", he)
		} else {
			hb := freshLocalName(fmt.Sprintf("_hb%d", i), used)
			fmt.Fprintf(&sb, "have %s : %d ^ (%s - %d) = %s * %d ^ (%s - %d) := by\n",
				hpow, pl.base, pVar, pl.shiftM, pl.basePow.String(), pl.base, pVar, pl.shiftK)
			fmt.Fprintf(&sb, "  have %s : %s - %d = (%s - %d) + %d := by omega\n", he, pVar, pl.shiftM, pVar, pl.shiftK, pl.delta)
			fmt.Fprintf(&sb, "  have %s : %d ^ %d = %s := by decide\n", hb, pl.base, pl.delta, pl.basePow.String())
			fmt.Fprintf(&sb, "  rw [%s, Nat.pow_add, %s, Nat.mul_comm]\n", he, hb)
		}
		fmt.Fprintf(&sb, "have %s : 1 ≤ %d ^ (%s - %d) := Nat.one_le_pow _ _ (by decide)\n", hge, pl.base, pVar, pl.shiftM)

		hypDvd := pl.hyp.hypName
		if pl.hyp.isModEq {
			hdv := freshLocalName(fmt.Sprintf("_hdv%d", i), used)
			fmt.Fprintf(&sb, "have %s : %s ∣ (%d ^ (%s - %d) - 1) := Nat.dvd_of_mod_eq_zero (by omega)\n",
				hdv, pVar, pl.base, pVar, pl.shiftM)
			hypDvd = hdv
		}
		termExpr := fmt.Sprintf("%s * (%d ^ (%s - %d) - 1)", pl.qCoeff.String(), pl.base, pVar, pl.shiftM)
		termProof := fmt.Sprintf("(Nat.dvd_mul_left_of_dvd %s %s)", hypDvd, pl.qCoeff.String())
		dvdSumExprs = append(dvdSumExprs, termExpr)
		dvdSumTerms = append(dvdSumTerms, termProof)
	}

	combExpr := dvdSumExprs[0]
	combProof := dvdSumTerms[0]
	for i := 1; i < len(dvdSumExprs); i++ {
		combExpr = fmt.Sprintf("(%s + %s)", combExpr, dvdSumExprs[i])
		combProof = fmt.Sprintf("(Nat.dvd_add %s %s)", combProof, dvdSumTerms[i])
	}

	hdvd := freshLocalName("_hdvd_all", used)
	heq := freshLocalName("_heq_align", used)
	goalSubStr := cmRenderExpr(goalSub, nil)
	fmt.Fprintf(&sb, "have %s : %s ∣ %s := %s\n", hdvd, pVar, combExpr, combProof)
	fmt.Fprintf(&sb, "have %s : %s = %s := by omega\n", heq, goalSubStr, combExpr)
	if goalIsModEq {
		if goalFlipped {
			fmt.Fprintf(&sb, "rw [%s]\nexact (Nat.mod_eq_zero_of_dvd %s).symm", heq, hdvd)
		} else {
			fmt.Fprintf(&sb, "rw [%s]\nexact Nat.mod_eq_zero_of_dvd %s", heq, hdvd)
		}
	} else {
		fmt.Fprintf(&sb, "rw [%s]\nexact %s", heq, hdvd)
	}
	return sb.String(), true
}

// ============================================================================
// Engine 7: Signed Int.gcd Ideal Divisibility
// (`∀ vars : Int, (Int.ofNat (Int.gcd A B)) ∣ P` for any `P ∈ ⟨A, B⟩`)
// ============================================================================

// normalizeIntGCDMethodSyntax rewrites method-style `x.gcd y` into `Int.gcd x y`
// and `↑e` / `(e : Int)` around gcd calls cleanly for cmParseStatement.
func extractIntGCDPair(e cmExpr) (cmExpr, cmExpr, bool) {
	// Peel casts like `Int.ofNat (Int.gcd a b)` or `(Int.gcd a b : Int)` or `↑(Int.gcd a b)`.
	switch x := e.(type) {
	case cmCast:
		return extractIntGCDPair(x.Sub)
	case cmCall:
		if (x.Fn == "Int.ofNat" || x.Fn == "Int.natCast") && len(x.Args) == 1 {
			return extractIntGCDPair(x.Args[0])
		}
		if (x.Fn == "Int.gcd" || x.Fn == "Nat.gcd") && len(x.Args) == 2 {
			return x.Args[0], x.Args[1], true
		}
	}
	return nil, nil, false
}

func synthIntGCDIdealDvd(stmt string) (string, bool) {
	if !strings.Contains(stmt, "gcd") || !strings.Contains(stmt, "∣") || !strings.Contains(stmt, "Int") {
		return "", false
	}
	if strings.Contains(stmt, "∃") || strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") {
		return "", false
	}
	// Normalize Lean dot-method syntax `a.gcd b` -> `Int.gcd a b` ONLY when parsed cleanly.
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return "", false
	}
	flat := cmFlatten(parsed)
	if len(flat.Binders) < 2 {
		return "", false
	}
	intVars := make([]string, 0, len(flat.Binders))
	intSet := make(map[string]bool, len(flat.Binders))
	for _, b := range flat.Binders {
		if b.Type != "Int" {
			return "", false
		}
		intVars = append(intVars, b.Name)
		intSet[b.Name] = true
	}
	goalCmp, okG := flat.Goal.(cmCmp)
	if !okG || goalCmp.Op != "∣" {
		return "", false
	}
	argA, argB, okPair := extractIntGCDPair(goalCmp.Left)
	if !okPair {
		return "", false
	}
	pPoly, okP := cmExprToPoly(goalCmp.Right, intVars, true, map[string]string{})
	if !okP {
		return "", false
	}

	// Fast general case: argA and argB are variables (equal or distinct).
	vA, okVA := argA.(cmVar)
	vB, okVB := argB.(cmVar)
	if !okVA || !okVB || !intSet[vA.Name] || !intSet[vB.Name] {
		return "", false
	}
	varIdx := make(map[string]int, len(intVars))
	for i, v := range intVars {
		varIdx[v] = i
	}
	iA, iB := varIdx[vA.Name], varIdx[vB.Name]

	// Partition every monomial of P into `A * Q_A + B * Q_B`.
	// If any monomial has deg(A) == 0 && deg(B) == 0, P ∉ ⟨A, B⟩ -> reject!
	qA := newRatPoly(intVars)
	qB := newRatPoly(intVars)
	nv := len(intVars)
	for k, c := range pPoly.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		if exps[iA] >= 1 {
			ne := make([]int, nv)
			copy(ne, exps)
			ne[iA]--
			qA.addExp(ne, new(big.Rat).SetInt(c))
		} else if exps[iB] >= 1 {
			ne := make([]int, nv)
			copy(ne, exps)
			ne[iB]--
			qB.addExp(ne, new(big.Rat).SetInt(c))
		} else {
			return "", false
		}
	}

	env := cmMakeLocalEnv(flat, stmt)
	used := make(map[string]bool, len(env.IntroNames)+16)
	for _, nm := range env.IntroNames {
		used[nm] = true
	}
	ka := freshLocalName("_hg_ka", used)
	kb := freshLocalName("_hg_kb", used)
	hka := freshLocalName("_hg_hka", used)
	hkb := freshLocalName("_hg_hkb", used)
	aN, bN := env.VarMap[vA.Name], env.VarMap[vB.Name]

	renderQ := func(q *ratPoly) (string, bool) {
		if len(q.terms) == 0 {
			return "0", true
		}
		return formatIntRatPoly(q, env.VarMap), true
	}
	qAStr, _ := renderQ(qA)
	qBStr, _ := renderQ(qB)

	var witParts []string
	if len(qA.terms) > 0 {
		witParts = append(witParts, fmt.Sprintf("%s * (%s)", ka, qAStr))
	}
	if len(qB.terms) > 0 {
		witParts = append(witParts, fmt.Sprintf("%s * (%s)", kb, qBStr))
	}
	wit := "0"
	if len(witParts) > 0 {
		wit = strings.Join(witParts, " + ")
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Int.gcd_dvd_left %s %s\n", ka, hka, aN, bN)
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Int.gcd_dvd_right %s %s\n", kb, hkb, aN, bN)
	fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", wit)
	fmt.Fprintf(&sb, "have _hg_eq : %s = (%s) * (%s) + (%s) * (%s) := by grind\n",
		cmRenderExpr(goalCmp.Right, env.VarMap), aN, qAStr, bN, qBStr)
	fmt.Fprintf(&sb, "rw [_hg_eq]\n")
	fmt.Fprintf(&sb, "have _hg_fin : (%s) * (%s) + (%s) * (%s) = (Int.ofNat (Int.gcd %s %s)) * (%s) := by\n",
		aN, qAStr, bN, qBStr, aN, bN, wit)
	fmt.Fprintf(&sb, "  have _h1 : %s = (Int.ofNat (Int.gcd %s %s)) * %s := %s\n", aN, aN, bN, ka, hka)
	fmt.Fprintf(&sb, "  have _h2 : %s = (Int.ofNat (Int.gcd %s %s)) * %s := %s\n", bN, aN, bN, kb, hkb)
	fmt.Fprintf(&sb, "  have _hsub : (%s) * (%s) + (%s) * (%s) = ((Int.ofNat (Int.gcd %s %s)) * %s) * (%s) + ((Int.ofNat (Int.gcd %s %s)) * %s) * (%s) := by\n",
		aN, qAStr, bN, qBStr, aN, bN, ka, qAStr, aN, bN, kb, qBStr)
	fmt.Fprintf(&sb, "    have := congrArg (· * (%s)) _h1; have := congrArg (· * (%s)) _h2; omega\n", qAStr, qBStr)
	sb.WriteString("  rw [_hsub]; grind\n")
	sb.WriteString("exact _hg_fin")
	return sb.String(), true
}

// ============================================================================
// Engine 8: Fermat-number / repeated-squaring coprimality
// (`∀ m [k/n], [m < n →] Nat.gcd (b^(2^m) + 1) (b^(2^n) + 1) = g`)
// ============================================================================

type fermatTowerExpr struct {
	baseLit   *big.Int // non-nil if constant base literal
	baseVar   string   // non-empty if variable base
	expVar    string   // m in 2^(m + off) or 2^(m + kVar + off)
	expAddVar string   // optional kVar in m + kVar + off
	expOffset int64    // >= 0
	expNode   cmExpr   // raw exponent node inside 2^(...)
}

func matchFermatNumber(e cmExpr) (fermatTowerExpr, bool) {
	b, ok := e.(cmBin)
	if !ok || b.Op != "+" {
		return fermatTowerExpr{}, false
	}
	var powExpr cmExpr
	if lit, okL := b.Right.(cmIntLit); okL && lit.Val.Cmp(big.NewInt(1)) == 0 {
		powExpr = b.Left
	} else if lit, okL := b.Left.(cmIntLit); okL && lit.Val.Cmp(big.NewInt(1)) == 0 {
		powExpr = b.Right
	} else {
		return fermatTowerExpr{}, false
	}
	pe, okP := powExpr.(cmBin)
	if !okP || pe.Op != "^" {
		return fermatTowerExpr{}, false
	}
	var ft fermatTowerExpr
	if bl, okBL := pe.Left.(cmIntLit); okBL && bl.Val.Sign() >= 0 {
		ft.baseLit = new(big.Int).Set(bl.Val)
	} else if bv, okBV := pe.Left.(cmVar); okBV {
		ft.baseVar = bv.Name
	} else {
		return fermatTowerExpr{}, false
	}
	ee, okE := pe.Right.(cmBin)
	if !okE || ee.Op != "^" {
		return fermatTowerExpr{}, false
	}
	two, ok2 := ee.Left.(cmIntLit)
	if !ok2 || two.Val.Cmp(big.NewInt(2)) != 0 {
		return fermatTowerExpr{}, false
	}
	// Parse linear exponent `v`, `v + c`, `v + k`, `v + k + c`, etc.
	var vars []string
	var constOff int64
	var collect func(x cmExpr) bool
	collect = func(x cmExpr) bool {
		switch n := x.(type) {
		case cmVar:
			vars = append(vars, n.Name)
			return true
		case cmIntLit:
			if !n.Val.IsInt64() || n.Val.Sign() < 0 {
				return false
			}
			constOff += n.Val.Int64()
			return true
		case cmBin:
			if n.Op != "+" {
				return false
			}
			return collect(n.Left) && collect(n.Right)
		default:
			return false
		}
	}
	if !collect(ee.Right) || len(vars) < 1 || len(vars) > 2 {
		return fermatTowerExpr{}, false
	}
	ft.expVar = vars[0]
	if len(vars) == 2 {
		ft.expAddVar = vars[1]
	}
	ft.expOffset = constOff
	ft.expNode = ee.Right
	return ft, true
}

func synthFermatAdjacentCoprime(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") || !strings.Contains(stmt, "^") {
		return "", false
	}
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") || strings.Contains(stmt, "NoetherPrime") {
		return "", false
	}
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return "", false
	}
	flat := cmFlatten(parsed)
	if _, okNat := gcdAllBindersNat(flat.Binders); !okNat {
		return "", false
	}
	goalCmp, okG := flat.Goal.(cmCmp)
	if !okG || goalCmp.Op != "=" {
		return "", false
	}
	var gcdCall cmCall
	var target int64
	if c, okC := goalCmp.Left.(cmCall); okC && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
		if l, okL := goalCmp.Right.(cmIntLit); okL && l.Val.IsInt64() {
			gcdCall, target = c, l.Val.Int64()
		} else {
			return "", false
		}
	} else if c, okC := goalCmp.Right.(cmCall); okC && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
		if l, okL := goalCmp.Left.(cmIntLit); okL && l.Val.IsInt64() {
			gcdCall, target = c, l.Val.Int64()
		} else {
			return "", false
		}
	} else {
		return "", false
	}

	ftA, okA := matchFermatNumber(gcdCall.Args[0])
	ftB, okB := matchFermatNumber(gcdCall.Args[1])
	if !okA || !okB {
		return "", false
	}
	// Require identical base.
	if ftA.baseVar != ftB.baseVar {
		return "", false
	}
	if ftA.baseVar == "" {
		if ftA.baseLit == nil || ftB.baseLit == nil || ftA.baseLit.Cmp(ftB.baseLit) != 0 {
			return "", false
		}
	}

	// Determine parity of base (0 = even, 1 = odd, -1 = unknown).
	baseParity := -1
	baseIsZero := false
	if ftA.baseVar == "" {
		if ftA.baseLit.Sign() == 0 {
			baseIsZero = true
			baseParity = 0
		} else {
			baseParity = int(new(big.Int).Mod(ftA.baseLit, big.NewInt(2)).Int64())
		}
	} else {
		for _, h := range flat.Hyps {
			if hc, okC := h.(cmCmp); okC && hc.Op == "=" {
				if bm, okM := hc.Left.(cmBin); okM && bm.Op == "%" {
					if bv, okV := bm.Left.(cmVar); okV && bv.Name == ftA.baseVar {
						if two, ok2 := bm.Right.(cmIntLit); ok2 && two.Val.Cmp(big.NewInt(2)) == 0 {
							if rem, okR := hc.Right.(cmIntLit); okR && (rem.Val.Cmp(big.NewInt(0)) == 0 || rem.Val.Cmp(big.NewInt(1)) == 0) {
								baseParity = int(rem.Val.Int64())
							}
						}
					}
				}
			}
		}
	}
	if baseParity == 0 && target != 1 {
		return "", false
	}
	if baseParity == 1 && target != 2 {
		return "", false
	}
	if baseParity < 0 {
		return "", false
	}

	// Identify smaller exponent `lo` and gap `d >= 1` (either constant or symbolic `k + c` or `n - m` with `m < n`).
	env := cmMakeLocalEnv(flat, stmt)
	loExpr, hiExpr := gcdCall.Args[0], gcdCall.Args[1]
	loFT, hiFT := ftA, ftB
	swapped := false
	gapExpr := ""
	gapPosProof := "by omega"
	useDiffFromOrder := false
	ordHypIdx := -1

	if ftA.expAddVar == "" && ftB.expAddVar == "" && ftA.expVar == ftB.expVar {
		if ftB.expOffset > ftA.expOffset {
			gapExpr = fmt.Sprintf("%d", ftB.expOffset-ftA.expOffset)
		} else if ftA.expOffset > ftB.expOffset {
			swapped = true
			loExpr, hiExpr, loFT, hiFT = hiExpr, loExpr, ftB, ftA
			gapExpr = fmt.Sprintf("%d", ftA.expOffset-ftB.expOffset)
		} else {
			return "", false
		}
	} else if ftA.expAddVar == "" && ftB.expAddVar != "" && (ftA.expVar == ftB.expVar || ftA.expVar == ftB.expAddVar) && ftB.expOffset >= ftA.expOffset+1 {
		kVar := ftB.expAddVar
		if ftA.expVar == ftB.expAddVar {
			kVar = ftB.expVar
		}
		gapExpr = fmt.Sprintf("(%s + %d)", env.VarMap[kVar], ftB.expOffset-ftA.expOffset)
	} else if ftB.expAddVar == "" && ftA.expAddVar != "" && (ftB.expVar == ftA.expVar || ftB.expVar == ftA.expAddVar) && ftA.expOffset >= ftB.expOffset+1 {
		swapped = true
		loExpr, hiExpr, loFT, hiFT = hiExpr, loExpr, ftB, ftA
		kVar := loFT.expAddVar
		kOther := hiFT.expAddVar
		if hiFT.expVar == loFT.expVar {
			kOther = hiFT.expAddVar
		} else {
			kOther = hiFT.expVar
		}
		_ = kVar
		gapExpr = fmt.Sprintf("(%s + %d)", env.VarMap[kOther], hiFT.expOffset-loFT.expOffset)
	} else if ftA.expAddVar == "" && ftB.expAddVar == "" && ftA.expVar != ftB.expVar && ftA.expOffset == 0 && ftB.expOffset == 0 {
		// Look for `ftA.expVar < ftB.expVar` or reverse in flat.Hyps.
		for hi, h := range flat.Hyps {
			hc, okC := h.(cmCmp)
			if !okC {
				continue
			}
			loV, hiV, okO := "", "", false
			if hc.Op == "<" {
				if v1, ok1 := hc.Left.(cmVar); ok1 {
					if v2, ok2 := hc.Right.(cmVar); ok2 {
						loV, hiV, okO = v1.Name, v2.Name, true
					}
				}
			} else if hc.Op == ">" {
				if v1, ok1 := hc.Right.(cmVar); ok1 {
					if v2, ok2 := hc.Left.(cmVar); ok2 {
						loV, hiV, okO = v1.Name, v2.Name, true
					}
				}
			}
			if !okO {
				continue
			}
			if loV == ftA.expVar && hiV == ftB.expVar {
				useDiffFromOrder = true
				ordHypIdx = hi
				gapExpr = fmt.Sprintf("(%s - %s)", env.VarMap[ftB.expVar], env.VarMap[ftA.expVar])
				break
			}
			if loV == ftB.expVar && hiV == ftA.expVar {
				swapped = true
				loExpr, hiExpr, loFT, hiFT = hiExpr, loExpr, ftB, ftA
				useDiffFromOrder = true
				ordHypIdx = hi
				gapExpr = fmt.Sprintf("(%s - %s)", env.VarMap[hiFT.expVar], env.VarMap[loFT.expVar])
				break
			}
		}
		if !useDiffFromOrder {
			return "", false
		}
	} else {
		return "", false
	}

	_ = loExpr
	_ = hiExpr
	bStr := ""
	if loFT.baseVar != "" {
		bStr = env.VarMap[loFT.baseVar]
	} else {
		bStr = loFT.baseLit.String()
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	if baseIsZero {
		// 0^(2^k) = 0 for all k since 2^k >= 1.
		sb.WriteString("have _hf_z : ∀ _k : Nat, 0 ^ (2 ^ _k) = 0 := fun _k => Nat.zero_pow (Nat.two_pow_pos _k)\n")
		sb.WriteString("simp [_hf_z]\n")
		return sb.String(), true
	}

	loExpStr := cmRenderExpr(loFT.expNode, env.VarMap)
	hiExpStr := cmRenderExpr(hiFT.expNode, env.VarMap)

	if swapped {
		sb.WriteString("rw [Nat.gcd_comm]\n")
	}
	if useDiffFromOrder {
		fmt.Fprintf(&sb, "have _hf_pow : %s ^ (2 ^ (%s)) = (%s ^ (2 ^ (%s))) ^ (2 ^ (%s)) := by\n", bStr, hiExpStr, bStr, loExpStr, gapExpr)
		fmt.Fprintf(&sb, "  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt %s)]\n", env.HypNames[ordHypIdx])
	} else {
		fmt.Fprintf(&sb, "have _hf_exp : %s = %s + %s := by omega\n", hiExpStr, loExpStr, gapExpr)
		fmt.Fprintf(&sb, "have _hf_pow : %s ^ (2 ^ (%s)) = (%s ^ (2 ^ (%s))) ^ (2 ^ (%s)) := by\n", bStr, hiExpStr, bStr, loExpStr, gapExpr)
		sb.WriteString("  rw [_hf_exp, Nat.pow_add, Nat.pow_mul]\n")
	}
	sb.WriteString("rw [_hf_pow]\n")
	// Prove core lemma: for any x >= 1 and d >= 1, x^(2^d) % (x+1) = 1.
	sb.WriteString("have _hf_sq : ∀ _x : Nat, 1 ≤ _x → (_x ^ 2) % (_x + 1) = 1 := by\n")
	sb.WriteString("  intro _x _hx\n")
	sb.WriteString("  obtain ⟨_t, rfl⟩ := Nat.exists_eq_add_of_le _hx\n")
	sb.WriteString("  have _he : (1 + _t) ^ 2 = (1 + _t + 1) * _t + 1 := by apply Int.ofNat.inj; grind\n")
	sb.WriteString("  rw [_he, Nat.mul_add_mod]\n")
	sb.WriteString("  exact Nat.mod_eq_of_lt (by omega)\n")
	sb.WriteString("have _hf_mod : ∀ _x _d : Nat, 1 ≤ _x → 1 ≤ _d → (_x ^ (2 ^ _d)) % (_x + 1) = 1 := by\n")
	sb.WriteString("  intro _x _d _hx _hd\n")
	sb.WriteString("  obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hd\n")
	sb.WriteString("  induction _u with\n")
	sb.WriteString("  | zero => simpa using _hf_sq _x _hx\n")
	sb.WriteString("  | succ _u _ih =>\n")
	sb.WriteString("    have _h2 : 2 ^ (1 + (_u + 1)) = 2 ^ (1 + _u) + 2 ^ (1 + _u) := by\n")
	sb.WriteString("      simp only [Nat.pow_add, Nat.pow_succ]; omega\n")
	sb.WriteString("    rw [_h2, Nat.pow_add, Nat.mul_mod, _ih (by omega)]\n")
	sb.WriteString("    exact Nat.mod_eq_of_lt (by omega)\n")
	// Prove x >= 1 (for base >= 1).
	if loFT.baseVar != "" {
		fmt.Fprintf(&sb, "by_cases _hf_bz : %s = 0\n", bStr)
		if baseParity == 0 {
			sb.WriteString("· simp [_hf_bz, Nat.zero_pow (Nat.two_pow_pos _)]\n")
		} else {
			sb.WriteString("· omega\n")
		}
		fmt.Fprintf(&sb, "have _hf_xpos : 1 ≤ %s ^ (2 ^ (%s)) := Nat.one_le_pow _ _ (by omega)\n", bStr, loExpStr)
	} else {
		fmt.Fprintf(&sb, "have _hf_xpos : 1 ≤ %s ^ (2 ^ (%s)) := Nat.one_le_pow _ _ (by decide)\n", bStr, loExpStr)
	}
	fmt.Fprintf(&sb, "have _hf_dpos : 1 ≤ %s := %s\n", gapExpr, gapPosProof)
	fmt.Fprintf(&sb, "have _hf_rem := _hf_mod (%s ^ (2 ^ (%s))) (%s) _hf_xpos _hf_dpos\n", bStr, loExpStr, gapExpr)
	if baseParity == 1 {
		sb.WriteString("have _hf_odd : ∀ _k : Nat, (" + bStr + " ^ _k) % 2 = 1 := by\n")
		sb.WriteString("  intro _k; induction _k with\n")
		sb.WriteString("  | zero => decide\n")
		sb.WriteString("  | succ _k _ih => rw [Nat.pow_succ, Nat.mul_mod, _ih]\n")
		fmt.Fprintf(&sb, "have _hf_xodd : (%s ^ (2 ^ (%s))) %% 2 = 1 := _hf_odd (2 ^ (%s))\n", bStr, loExpStr, loExpStr)
		fmt.Fprintf(&sb, "generalize %s ^ (2 ^ (%s)) = _hf_x at _hf_xpos _hf_rem _hf_xodd ⊢\n", bStr, loExpStr)
	} else {
		fmt.Fprintf(&sb, "have _hf_b2 : 2 ∣ %s := by omega\n", bStr)
		fmt.Fprintf(&sb, "have _hf_x2 : 2 ∣ %s ^ (2 ^ (%s)) := by\n", bStr, loExpStr)
		fmt.Fprintf(&sb, "  obtain ⟨_q, _hq⟩ := Nat.exists_eq_add_of_le (Nat.one_le_pow %s 2 (by decide))\n", loExpStr)
		fmt.Fprintf(&sb, "  rw [_hq, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_trans _hf_b2 (Nat.dvd_mul_right _ _)\n")
		fmt.Fprintf(&sb, "generalize %s ^ (2 ^ (%s)) = _hf_x at _hf_xpos _hf_rem _hf_x2 ⊢\n", bStr, loExpStr)
	}
	sb.WriteString("have _hf_dvd2 : Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1) ∣ 2 := by\n")
	sb.WriteString("  have _h1 := Nat.gcd_dvd_left (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1)\n")
	sb.WriteString("  have _h2 := Nat.gcd_dvd_right (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1)\n")
	sb.WriteString("  have _hdm : _hf_x ^ (2 ^ (" + gapExpr + ")) = (_hf_x + 1) * (_hf_x ^ (2 ^ (" + gapExpr + ")) / (_hf_x + 1)) + 1 := by\n")
	sb.WriteString("    have _h := Nat.div_add_mod (_hf_x ^ (2 ^ (" + gapExpr + "))) (_hf_x + 1); rw [_hf_rem] at _h; exact _h.symm\n")
	sb.WriteString("  have _hmul : Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1) ∣ (_hf_x + 1) * (_hf_x ^ (2 ^ (" + gapExpr + ")) / (_hf_x + 1)) :=\n")
	sb.WriteString("    Nat.dvd_trans _h1 (Nat.dvd_mul_right _ _)\n")
	sb.WriteString("  have _hsum : Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1) ∣ (_hf_x + 1) * (_hf_x ^ (2 ^ (" + gapExpr + ")) / (_hf_x + 1)) + 2 := by\n")
	sb.WriteString("    have _heq : _hf_x ^ (2 ^ (" + gapExpr + ")) + 1 = (_hf_x + 1) * (_hf_x ^ (2 ^ (" + gapExpr + ")) / (_hf_x + 1)) + 2 := by omega\n")
	sb.WriteString("    exact Eq.mp (congrArg (Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1) ∣ ·) _heq) _h2\n")
	sb.WriteString("  exact (Nat.dvd_add_right _hmul).mp _hsum\n")
	if baseParity == 0 {
		sb.WriteString("have _hf_n2 : ¬ (2 ∣ Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1)) := by\n")
		sb.WriteString("  intro _hc; have _h := Nat.dvd_trans _hc (Nat.gcd_dvd_left _ _); omega\n")
		sb.WriteString("have _hf_le := Nat.le_of_dvd (by decide) _hf_dvd2\n")
		sb.WriteString("have _hf_pos : 0 < Nat.gcd (_hf_x + 1) (_hf_x ^ (2 ^ (" + gapExpr + ")) + 1) := Nat.gcd_pos_of_pos_left _ (by omega)\n")
		sb.WriteString("omega")
	} else {
		sb.WriteString("have _hf_2l : 2 ∣ _hf_x + 1 := by omega\n")
		sb.WriteString("have _hf_2r : 2 ∣ _hf_x ^ (2 ^ (" + gapExpr + ")) + 1 := by\n")
		sb.WriteString("  have : (_hf_x ^ (2 ^ (" + gapExpr + "))) % 2 = 1 := by\n")
		sb.WriteString("    clear _hf_rem _hf_dvd2 _hf_2l\n")
		sb.WriteString("    induction (2 ^ (" + gapExpr + ")) with\n")
		sb.WriteString("    | zero => rfl\n")
		sb.WriteString("    | succ _k _ih => rw [Nat.pow_succ, Nat.mul_mod, _ih, _hf_xodd]\n")
		sb.WriteString("  omega\n")
		sb.WriteString("exact Nat.dvd_antisymm _hf_dvd2 (Nat.dvd_gcd _hf_2l _hf_2r)")
	}
	return sb.String(), true
}

// ===========================================================================
// Wave 2: General Sophie Germain Quartic Factorization & Factor Rigidity
//   ∀ x y : Int,
//     x^4 + 4*c^4*y^4 = ((x - c*y)^2 + (c*y)^2) * ((x + c*y)^2 + (c*y)^2) ∧
//     (y ≠ 0 → ¬ (x*x = c*c ∧ y*y = 1) →
//       (x - c*y)^2 + (c*y)^2 > 1 ∧ (x + c*y)^2 + (c*y)^2 > 1)
// ===========================================================================

func synthSophieGermainQuartic(stmt string) (string, bool) {
	norm := strings.TrimSpace(strings.ReplaceAll(stmt, "\r\n", "\n"))
	if !strings.Contains(norm, "Int") || !strings.Contains(norm, "^") || strings.Contains(norm, "∃") {
		return "", false
	}
	toks, err := lexCex(norm)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: true, allowCasts: true}
	order, err := p.parseQuantifiersOfType("Int")
	if err != nil || len(order) != 2 || order[0] == order[1] {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}
	topAnd, ok := body.(binProp)
	if !ok || topAnd.op != tokAnd {
		return "", false
	}
	// First conjunct: polynomial equality `lhs = f1 * f2`.
	eqNode, okE := topAnd.left.(cmpProp)
	if !okE || eqNode.op != tokEq || !isPureIntPolyArith(eqNode.left) || !isPureIntPolyArith(eqNode.right) {
		return "", false
	}
	xV, yV := order[0], order[1]
	vars := []string{xV, yV}
	lhsP, okL := arithToRatPoly(eqNode.left, vars)
	rhsP, okR := arithToRatPoly(eqNode.right, vars)
	if !okL || !okR || len(lhsP.sub(rhsP).terms) != 0 {
		return "", false
	}
	// Extract exact positive integer `c` from `lhsP = x^4 + 4*c^4*y^4` (possibly swapped x/y).
	extractSG := func(poly *ratPoly, aV, bV string) (c int64, ok bool) {
		if len(poly.terms) != 2 {
			return 0, false
		}
		aIdx, bIdx := 0, 1
		if aV == order[1] {
			aIdx, bIdx = 1, 0
		}
		var hasA4, hasB4 bool
		var coeffB4 int64
		for k, coeff := range poly.terms {
			if !coeff.IsInt() || !coeff.Num().IsInt64() {
				return 0, false
			}
			exps := parseMonoKey(k, 2)
			if len(exps) != 2 {
				return 0, false
			}
			cv := coeff.Num().Int64()
			if exps[aIdx] == 4 && exps[bIdx] == 0 && cv == 1 {
				hasA4 = true
			} else if exps[aIdx] == 0 && exps[bIdx] == 4 && cv > 0 && cv%4 == 0 {
				hasB4 = true
				coeffB4 = cv / 4
			} else {
				return 0, false
			}
		}
		if !hasA4 || !hasB4 {
			return 0, false
		}
		// Find integer c >= 1 with c^4 == coeffB4.
		for cc := int64(1); cc <= 32; cc++ {
			if cc*cc*cc*cc == coeffB4 {
				return cc, true
			}
		}
		return 0, false
	}
	swappedXY := false
	cVal, okC := extractSG(lhsP, xV, yV)
	if !okC {
		cVal, okC = extractSG(lhsP, yV, xV)
		if !okC {
			return "", false
		}
		xV, yV = yV, xV
		swappedXY = true
	}
	// Check right-hand side is a product of the two quadratic factors:
	//   fMinus = (x - c*y)^2 + (c*y)^2,  fPlus = (x + c*y)^2 + (c*y)^2.
	mulNode, okM := eqNode.right.(binArith)
	if !okM || mulNode.op != tokStar {
		return "", false
	}
	isFactor := func(expr arithNode, sign int64) bool {
		fp, okF := arithToRatPoly(expr, vars)
		if !okF {
			return false
		}
		// (x + sign*c*y)^2 + (c*y)^2 = x^2 + 2*sign*c*x*y + 2*c^2*y^2
		xIdx, yIdx := 0, 1
		if swappedXY {
			xIdx, yIdx = 1, 0
		}
		want := newRatPoly(vars)
		e20 := make([]int, 2)
		e20[xIdx] = 2
		e11 := make([]int, 2)
		e11[xIdx], e11[yIdx] = 1, 1
		e02 := make([]int, 2)
		e02[yIdx] = 2
		want.setExp(e20, big.NewRat(1, 1))
		want.setExp(e11, big.NewRat(2*sign*cVal, 1))
		want.setExp(e02, big.NewRat(2*cVal*cVal, 1))
		return len(fp.sub(want).terms) == 0
	}
	if !((isFactor(mulNode.left, -1) && isFactor(mulNode.right, 1)) || (isFactor(mulNode.left, 1) && isFactor(mulNode.right, -1))) {
		return "", false
	}
	// Check second conjunct: `y ≠ 0 → ¬ (x*x = c*c ∧ y*y = 1) → f1 > 1 ∧ f2 > 1`.
	imp1, okI1 := topAnd.right.(binProp)
	if !okI1 || imp1.op != tokArrow {
		return "", false
	}
	imp2, okI2 := imp1.right.(binProp)
	if !okI2 || imp2.op != tokArrow {
		return "", false
	}
	// Premise 1: y ≠ 0
	p1, okP1 := imp1.left.(cmpProp)
	if !okP1 || p1.op != tokNeq {
		return "", false
	}
	isYNeq0 := false
	if vr, okV := p1.left.(varRef); okV && vr.name == yV {
		if lit, okI := p1.right.(intLit); okI && lit.val.Sign() == 0 {
			isYNeq0 = true
		}
	} else if vr, okV := p1.right.(varRef); okV && vr.name == yV {
		if lit, okI := p1.left.(intLit); okI && lit.val.Sign() == 0 {
			isYNeq0 = true
		}
	}
	if !isYNeq0 {
		return "", false
	}
	// Premise 2: ¬ (x*x = c*c ∧ y*y = 1) (only support c == 1 directly or general c >= 1).
	np, okN := imp2.left.(notProp)
	if !okN {
		return "", false
	}
	andEx, okAE := np.sub.(binProp)
	if !okAE || andEx.op != tokAnd {
		return "", false
	}
	isVarSqEq := func(pr propNode, vName string, wantVal int64) bool {
		cp, okC := pr.(cmpProp)
		if !okC || cp.op != tokEq {
			return false
		}
		checkSide := func(sqE, cE arithNode) bool {
			cl, okI := cE.(intLit)
			if !okI || !cl.val.IsInt64() || cl.val.Int64() != wantVal {
				return false
			}
			sp, okS := arithToRatPoly(sqE, vars)
			if !okS || len(sp.terms) != 1 {
				return false
			}
			vi := 0
			if vName == order[1] {
				vi = 1
			}
			for k, coeff := range sp.terms {
				exps := parseMonoKey(k, 2)
				return len(exps) == 2 && coeff.Cmp(big.NewRat(1, 1)) == 0 && exps[vi] == 2 && exps[1-vi] == 0
			}
			return false
		}
		return checkSide(cp.left, cp.right) || checkSide(cp.right, cp.left)
	}
	c2 := cVal * cVal
	if !((isVarSqEq(andEx.left, xV, c2) && isVarSqEq(andEx.right, yV, 1)) ||
		(isVarSqEq(andEx.left, yV, 1) && isVarSqEq(andEx.right, xV, c2))) {
		return "", false
	}
	// Conclusion: `fMinus > 1 ∧ fPlus > 1` (or `1 < ...`, either order).
	gAnd, okGA := imp2.right.(binProp)
	if !okGA || gAnd.op != tokAnd {
		return "", false
	}
	isFacGt1 := func(pr propNode, sign int64) bool {
		cp, okC := pr.(cmpProp)
		if !okC {
			return false
		}
		var fac arithNode
		if cp.op == tokGt {
			if lit, okI := cp.right.(intLit); okI && lit.val.IsInt64() && lit.val.Int64() == 1 {
				fac = cp.left
			}
		} else if cp.op == tokLt {
			if lit, okI := cp.left.(intLit); okI && lit.val.IsInt64() && lit.val.Int64() == 1 {
				fac = cp.right
			}
		}
		return fac != nil && isFactor(fac, sign)
	}
	if !((isFacGt1(gAnd.left, -1) && isFacGt1(gAnd.right, 1)) ||
		(isFacGt1(gAnd.left, 1) && isFacGt1(gAnd.right, -1))) {
		return "", false
	}

	intro := "_gd_x _gd_y"
	if swappedXY {
		intro = "_gd_y _gd_x"
	}
	// Notice: if cVal > 1, then since y ≠ 0, (c*y)^2 >= c^2 >= 4 > 1 automatically!
	// If cVal == 1, then y^2 >= 1; if y^2 >= 4 done; if y^2 = 1 and (x ± y)^2 = 0, then x = ∓y so x^2 = 1, contradiction!
	lines := []string{
		"intro " + intro,
		"constructor",
		"· simp only [Int.pow_succ, Int.pow_zero]; grind",
		"· intro _gd_hy _gd_hn",
		"  have _gd_hpos : ∀ _gd_s : Int, _gd_s ≠ 0 → _gd_s * _gd_s ≥ 1 := by",
		"    intro _gd_s _gd_hs; have _gd_h : 1 ≤ _gd_s ∨ _gd_s ≤ -1 := by omega",
		"    rcases _gd_h with _gd_h1 | _gd_h2 <;> nlinarith_fallback",
	}
	// Replace placeholder with pure core Lean 4 (no nlinarith!).
	lines[len(lines)-1] = "    rcases _gd_h with _gd_h1 | _gd_h2\n    · have : 0 ≤ (_gd_s - 1) * (_gd_s + 1) := Int.mul_nonneg (by omega) (by omega); grind\n    · have : 0 ≤ (-_gd_s - 1) * (-_gd_s + 1) := Int.mul_nonneg (by omega) (by omega); grind"
	lines = append(lines,
		"  have _gd_hsq : ∀ _gd_t : Int, 0 ≤ _gd_t * _gd_t := by",
		"    intro _gd_t",
		"    by_cases _gd_ht : 0 ≤ _gd_t",
		"    · exact Int.mul_nonneg _gd_ht _gd_ht",
		"    · have _gd_hn' := Int.mul_nonneg (show 0 ≤ -_gd_t by omega) (show 0 ≤ -_gd_t by omega)",
		"      grind",
		fmt.Sprintf("  have _gd_hf : ∀ _gd_s : Int, (_gd_s = -1 ∨ _gd_s = 1) → (_gd_x + _gd_s * (%d * _gd_y)) ^ 2 + (%d * _gd_y) ^ 2 > 1 := by", cVal, cVal),
		"    intro _gd_s _gd_hs",
		"    have _gd_ht := _gd_hpos _gd_y _gd_hy",
		fmt.Sprintf("    have _gd_h1 : ((_gd_x + _gd_s * (%d * _gd_y)) ^ 2) = (_gd_x + _gd_s * (%d * _gd_y)) * (_gd_x + _gd_s * (%d * _gd_y)) := by simp only [Int.pow_succ, Int.pow_zero]; grind", cVal, cVal, cVal),
		fmt.Sprintf("    have _gd_h2 : (%d * _gd_y) ^ 2 = (%d * _gd_y) * (%d * _gd_y) := by simp only [Int.pow_succ, Int.pow_zero]; grind", cVal, cVal, cVal),
		fmt.Sprintf("    have _gd_hd_nn : 0 ≤ (_gd_x + _gd_s * (%d * _gd_y)) * (_gd_x + _gd_s * (%d * _gd_y)) := _gd_hsq _", cVal, cVal),
		"    rw [_gd_h1, _gd_h2]",
	)
	if cVal > 1 {
		lines = append(lines,
			fmt.Sprintf("    have _gd_hcy2 : (%d * _gd_y) * (%d * _gd_y) = %d * (_gd_y * _gd_y) := by grind", cVal, cVal, cVal*cVal),
			"    omega",
		)
	} else {
		lines = append(lines,
			"    have _gd_h1y : (1 * _gd_y) * (1 * _gd_y) = _gd_y * _gd_y := by grind",
			"    rw [_gd_h1y]",
			"    by_cases _gd_hd0 : _gd_x + _gd_s * (1 * _gd_y) = 0",
			"    · by_cases _gd_hy1 : _gd_y = 1 ∨ _gd_y = -1",
			"      · exfalso; apply _gd_hn",
			"        rcases _gd_hs with _gd_rs | _gd_rs <;> rcases _gd_hy1 with _gd_ry | _gd_ry <;> (subst _gd_rs; subst _gd_ry; constructor <;> grind)",
			"      · have _gd_hge : _gd_y * _gd_y ≥ 4 := by",
			"          have _gd_hb : 2 ≤ _gd_y ∨ _gd_y ≤ -2 := by omega",
			"          rcases _gd_hb with _gd_a | _gd_a",
			"          · have := Int.mul_nonneg (show 0 ≤ _gd_y - 2 by omega) (show 0 ≤ _gd_y + 2 by omega); grind",
			"          · have := Int.mul_nonneg (show 0 ≤ -_gd_y - 2 by omega) (show 0 ≤ -_gd_y + 2 by omega); grind",
			"        omega",
			"    · have _gd_hdp := _gd_hpos _ _gd_hd0",
			"      omega",
		)
	}
	lines = append(lines,
		"  exact ⟨by have := _gd_hf (-1) (Or.inl rfl); simp only [Int.pow_succ, Int.pow_zero] at this ⊢; grind, by have := _gd_hf 1 (Or.inr rfl); simp only [Int.pow_succ, Int.pow_zero] at this ⊢; grind⟩",
	)
	return strings.Join(lines, "\n"), true
}

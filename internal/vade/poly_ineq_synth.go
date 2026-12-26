package vade

import (
	"fmt"
	"math/big"
	"regexp"
	"sort"
	"strings"

	"noether/internal/kernel"
)

// SynthesizeAlgebraicProof synthesizes a zero-Mathlib, pure core Lean 4 proof
// body for:
//   - Linear GCD divisibility (`Nat.gcd a b ∣ linear_comb(a, b)`)
//   - Nonlinear polynomial identities over `Int` and `Nat` (including conditional
//     absolute-difference identities like Brahmagupta-Fibonacci via `Int.ofNat_sub` + `grind`)
//   - Direct nonnegative-cone polynomial inequalities over `Nat`
//   - Symmetric 2- and 3-variable Gap-Cone polynomial inequalities over `Nat`
//     (Muirhead / AM-GM / Cubic / Schur / Quartic cones)
//   - Exact rational Gram-matrix Sum-of-Squares (SOS) inequalities over `Int` and `Nat`
//     bridging `SynthesizeSOS` (`sos_synth.go`) directly into Lean 4 core `grind`
//
// Every synthesized proof is independently verified by Lean 4 + `#print axioms`
// with zero AI calls and zero Mathlib.
func SynthesizeAlgebraicProof(stmt string) (string, bool) {
	if body, ok := synthLinearGCDDivisibility(stmt); ok {
		return body, true
	}
	if body, ok := synthConditionalNatSubIdentity(stmt); ok {
		return body, true
	}
	if body, ok := synthPolyEqualityOrInequality(stmt); ok {
		return body, true
	}
	return "", false
}

// ============================================================================
// Engine 1: Linear GCD Divisibility (`Nat.gcd a b ∣ expr(a, b)`)
// ============================================================================

func synthLinearGCDDivisibility(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") || !strings.Contains(stmt, "∣") {
		return "", false
	}
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) < 2 || len(order) > 6 {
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
	call, ok := dvd.left.(callArith)
	if !ok || call.fn != "Nat.gcd" || len(call.args) != 2 {
		return "", false
	}
	va, okA := call.args[0].(varRef)
	vb, okB := call.args[1].(varRef)
	if !okA || !okB {
		return "", false
	}
	proofTerm, ok := buildGCDDivProof(dvd.right, va.name, vb.name)
	if !ok {
		return "", false
	}
	return fmt.Sprintf("intro %s\nexact %s", strings.Join(order, " "), proofTerm), true
}

func renderPlainNatArith(node arithNode) (string, bool) {
	switch n := node.(type) {
	case intLit:
		return n.val.String(), true
	case varRef:
		return n.name, true
	case binArith:
		l, okL := renderPlainNatArith(n.left)
		r, okR := renderPlainNatArith(n.right)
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
	default:
		return "", false
	}
}

func buildGCDDivProof(node arithNode, a, b string) (string, bool) {
	switch n := node.(type) {
	case varRef:
		if n.name == a {
			return fmt.Sprintf("(Nat.gcd_dvd_left %s %s)", a, b), true
		}
		if n.name == b {
			return fmt.Sprintf("(Nat.gcd_dvd_right %s %s)", a, b), true
		}
		return "", false
	case binArith:
		switch n.op {
		case tokPlus:
			pl, okL := buildGCDDivProof(n.left, a, b)
			pr, okR := buildGCDDivProof(n.right, a, b)
			if okL && okR {
				return fmt.Sprintf("(Nat.dvd_add %s %s)", pl, pr), true
			}
			return "", false
		case tokStar:
			if pr, okR := buildGCDDivProof(n.right, a, b); okR {
				ls, okL := renderPlainNatArith(n.left)
				rs, okRS := renderPlainNatArith(n.right)
				if okL && okRS {
					return fmt.Sprintf("(Nat.dvd_trans %s (Nat.dvd_mul_left %s %s))", pr, rs, ls), true
				}
			}
			if pl, okL := buildGCDDivProof(n.left, a, b); okL {
				ls, okLS := renderPlainNatArith(n.left)
				rs, okR := renderPlainNatArith(n.right)
				if okLS && okR {
					return fmt.Sprintf("(Nat.dvd_trans %s (Nat.dvd_mul_right %s %s))", pl, ls, rs), true
				}
			}
			return "", false
		default:
			return "", false
		}
	default:
		return "", false
	}
}

// ============================================================================
// Engine 2: Conditional Nat-Subtraction Polynomial Identities (e.g. Brahmagupta)
// ============================================================================

var reCondNatIf = regexp.MustCompile(`\(\s*if\s+(.+?)\s*(≥|>=|≤|<=)\s*(.+?)\s+then\s+(.+?)\s+else\s+(.+?)\s*\)$`)

func synthConditionalNatSubIdentity(stmt string) (string, bool) {
	if !strings.Contains(stmt, " if ") && !strings.Contains(stmt, "(if ") {
		return "", false
	}
	if !strings.Contains(stmt, "Nat") || !strings.Contains(stmt, "=") {
		return "", false
	}
	prefix, body := splitLeadingForallPrefix(stmt)
	if prefix == "" {
		return "", false
	}
	// Parse binder variables via lexCex on a dummy equality using prefix.
	toks, err := lexCex(prefix + "0 = 0")
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) == 0 || len(order) > 4 {
		return "", false
	}

	// Match a single top-level equality `LHS = RHS_prefix + (if A ≥ B then T else E)`.
	eqIdx := strings.IndexByte(body, '=')
	if eqIdx <= 0 {
		return "", false
	}
	lhsStr := strings.TrimSpace(body[:eqIdx])
	rhsStr := strings.TrimSpace(body[eqIdx+1:])
	m := reCondNatIf.FindStringSubmatchIndex(rhsStr)
	if m == nil {
		return "", false
	}
	rhsPrefix := rhsStr[:m[0]]
	condA := strings.TrimSpace(rhsStr[m[2]:m[3]])
	condOp := strings.TrimSpace(rhsStr[m[4]:m[5]])
	condB := strings.TrimSpace(rhsStr[m[6]:m[7]])
	thenBranch := strings.TrimSpace(rhsStr[m[8]:m[9]])
	elseBranch := strings.TrimSpace(rhsStr[m[10]:m[11]])

	rhsThen := rhsPrefix + "(" + thenBranch + ")"
	rhsElse := rhsPrefix + "(" + elseBranch + ")"

	// Verify both branches are exact polynomial identities over Q using ratPoly.
	pLHS, err0 := parseRatPoly(lhsStr, order)
	pThen, err1 := parseRatPoly(rhsThen, order)
	pElse, err2 := parseRatPoly(rhsElse, order)
	if err0 != nil || err1 != nil || err2 != nil {
		return "", false
	}
	if len(pLHS.sub(pThen).terms) != 0 || len(pLHS.sub(pElse).terms) != 0 {
		return "", false
	}
	if pLHS.totalDegree() < 2 {
		return "", false
	}

	// Build exact `Int.ofNat_sub` bridges for each branch.
	var thenSub, elseSub string
	if condOp == "≥" || condOp == ">=" {
		thenSub = fmt.Sprintf("have _hsub : ((%s - %s : Nat) : Int) = (%s : Int) - (%s : Int) := Int.ofNat_sub _hc", condA, condB, condA, condB)
		elseSub = fmt.Sprintf("have _hle : %s ≤ %s := by omega\n    have _hsub : ((%s - %s : Nat) : Int) = (%s : Int) - (%s : Int) := Int.ofNat_sub _hle", condA, condB, condB, condA, condB, condA)
	} else {
		thenSub = fmt.Sprintf("have _hsub : ((%s - %s : Nat) : Int) = (%s : Int) - (%s : Int) := Int.ofNat_sub _hc", condB, condA, condB, condA)
		elseSub = fmt.Sprintf("have _hle : %s ≤ %s := by omega\n    have _hsub : ((%s - %s : Nat) : Int) = (%s : Int) - (%s : Int) := Int.ofNat_sub _hle", condB, condA, condA, condB, condA, condB)
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	sb.WriteString("split\n")
	sb.WriteString("· rename_i _hc\n")
	fmt.Fprintf(&sb, "  have _hi : ((%s : Nat) : Int) = ((%s : Nat) : Int) := by\n", lhsStr, rhsThen)
	fmt.Fprintf(&sb, "    %s\n", thenSub)
	sb.WriteString("    grind\n")
	sb.WriteString("  exact Int.ofNat.inj _hi\n")
	sb.WriteString("· rename_i _hc\n")
	fmt.Fprintf(&sb, "  have _hi : ((%s : Nat) : Int) = ((%s : Nat) : Int) := by\n", lhsStr, rhsElse)
	fmt.Fprintf(&sb, "    %s\n", elseSub)
	sb.WriteString("    grind\n")
	sb.WriteString("  exact Int.ofNat.inj _hi")
	return sb.String(), true
}

// ============================================================================
// Engines 3, 4, 5: Polynomial Identities, Direct Cone, Symmetric Gap-Cone & SOS
// ============================================================================

func arithToRatPoly(node arithNode, vars []string) (*ratPoly, bool) {
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	var conv func(a arithNode) (*ratPoly, bool)
	conv = func(a arithNode) (*ratPoly, bool) {
		switch n := a.(type) {
		case intLit:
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
		case negArith:
			sub, ok := conv(n.sub)
			if !ok {
				return nil, false
			}
			return sub.neg(), true
		case binArith:
			switch n.op {
			case tokPlus:
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				return l.add(r), true
			case tokMinus:
				if !n.signed {
					return nil, false // Nat saturating subtraction is non-ring.
				}
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				return l.sub(r), true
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
				if exp < 0 || exp > 6 {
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

func isIntPolyAllNonneg(p *ratPoly) bool {
	if len(p.terms) == 0 {
		return true
	}
	for _, c := range p.terms {
		if c.Sign() < 0 || !c.IsInt() {
			return false
		}
	}
	return true
}

func isPolySymmetric(p *ratPoly) bool {
	nv := len(p.vars)
	if nv < 2 || nv > 3 {
		return false
	}
	// Check invariance under swapping adjacent indices (0,1) and (1,2) — generates S_2 and S_3.
	checkSwap := func(i, j int) bool {
		for k, c := range p.terms {
			exps := parseMonoKey(k, nv)
			exps[i], exps[j] = exps[j], exps[i]
			c2, ok := p.terms[monoKey(exps)]
			if !ok || c.Cmp(c2) != 0 {
				return false
			}
		}
		return true
	}
	if !checkSwap(0, 1) {
		return false
	}
	if nv == 3 && !checkSwap(1, 2) {
		return false
	}
	return true
}

// substituteRatPoly replaces each variable vars[i] with subs[i] (polynomials in newVars).
func substituteRatPoly(p *ratPoly, newVars []string, subs []*ratPoly) *ratPoly {
	out := newRatPoly(newVars)
	nv := len(p.vars)
	for k, c := range p.terms {
		exps := parseMonoKey(k, nv)
		term := newRatPolyConst(newVars, c)
		for i, e := range exps {
			for j := 0; j < e; j++ {
				term = term.mul(subs[i])
			}
		}
		out = out.add(term)
	}
	return out
}

func sortedMonoKeys(p *ratPoly) []string {
	keys := make([]string, 0, len(p.terms))
	for k := range p.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// emitIntMonomNonnegProof emits Lean 4 `have _m_i : (0 : Int) ≤ <monom> := ...`
// lines for every nonzero monomial in a nonnegative integer polynomial `p` over
// Nat-cast variables `vars`, and returns the sum expression `<c_0 * monom_0 + ...>`.
func emitNatCastPolyNonnegBlock(p *ratPoly, indent string) (sumExpr string, setupLines []string) {
	var parts []string
	varLines := make([]string, len(p.vars))
	for i, v := range p.vars {
		varLines[i] = fmt.Sprintf("%shave _hn%d : (0 : Int) ≤ (%s : Int) := Int.natCast_nonneg %s", indent, i, v, v)
	}
	setupLines = append(setupLines, varLines...)

	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "(0 : Int)", setupLines
	}

	nv := len(p.vars)
	for idx, k := range keys {
		c := p.terms[k]
		coeffInt := new(big.Int).Set(c.Num())
		exps := parseMonoKey(k, nv)

		var factors []string
		var proofTerms []string
		for i, e := range exps {
			for j := 0; j < e; j++ {
				factors = append(factors, fmt.Sprintf("(%s : Int)", p.vars[i]))
				proofTerms = append(proofTerms, fmt.Sprintf("_hn%d", i))
			}
		}

		if len(factors) == 0 {
			parts = append(parts, fmt.Sprintf("(%s : Int)", coeffInt.String()))
			continue
		}

		monomExpr := factors[0]
		monomProof := proofTerms[0]
		for j := 1; j < len(factors); j++ {
			monomExpr = fmt.Sprintf("(%s * %s)", monomExpr, factors[j])
			monomProof = fmt.Sprintf("(Int.mul_nonneg %s %s)", monomProof, proofTerms[j])
		}
		setupLines = append(setupLines, fmt.Sprintf("%shave _m%d : (0 : Int) ≤ %s := %s", indent, idx, monomExpr, monomProof))
		if coeffInt.Cmp(big.NewInt(1)) == 0 {
			parts = append(parts, monomExpr)
		} else {
			parts = append(parts, fmt.Sprintf("(%s * %s)", coeffInt.String(), monomExpr))
		}
	}
	return strings.Join(parts, " + "), setupLines
}

func synthPolyEqualityOrInequality(stmt string) (string, bool) {
	// Fast reject statements with quantifiers/operators outside pure Nat/Int polynomials.
	if strings.Contains(stmt, "%") || strings.Contains(stmt, "∣") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") {
		return "", false
	}

	isInt := strings.Contains(stmt, ": Int")
	isNat := strings.Contains(stmt, ": Nat")
	if isInt == isNat {
		return "", false
	}

	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: isInt, allowCasts: isInt}
	var wantType string
	if isInt {
		wantType = "Int"
	} else {
		wantType = "Nat"
	}
	order, err := p.parseQuantifiersOfType(wantType)
	if err != nil || len(order) == 0 || len(order) > 4 {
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
	if !ok {
		return "", false
	}

	pL, okL := arithToRatPoly(cmp.left, order)
	pR, okR := arithToRatPoly(cmp.right, order)
	if !okL || !okR {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}

	// Engine 3: Nonlinear Polynomial Identity (`LHS = RHS`).
	if cmp.op == tokEq {
		diff := pR.sub(pL)
		if len(diff.terms) != 0 {
			return "", false
		}
		// Keep linear deg<=1 identities for `omega`/escalation tests.
		if pL.totalDegree() < 2 && pR.totalDegree() < 2 {
			return "", false
		}
		if isInt {
			return fmt.Sprintf("intro %s\ngrind", strings.Join(order, " ")), true
		}
		lStr := renderQuotArith(cmp.left, idMap, false)
		rStr := renderQuotArith(cmp.right, idMap, false)
		return fmt.Sprintf("intro %s\nhave _hc : ((%s : Nat) : Int) = ((%s : Nat) : Int) := by grind\nexact Int.ofNat.inj _hc",
			strings.Join(order, " "), lStr, rStr), true
	}

	// Normalize inequalities to `loNode ≤ hiNode` (`diff = hi - lo ≥ 0`).
	var loNode, hiNode arithNode
	var pLo, pHi *ratPoly
	switch cmp.op {
	case tokLe:
		loNode, hiNode = cmp.left, cmp.right
		pLo, pHi = pL, pR
	case tokGe:
		loNode, hiNode = cmp.right, cmp.left
		pLo, pHi = pR, pL
	default:
		return "", false
	}

	diff := pHi.sub(pLo)
	deg := diff.totalDegree()
	if deg < 2 || deg > 4 {
		return "", false
	}

	// Engine 4A: Direct Nonnegative-Cone over `Nat`.
	if !isInt && isIntPolyAllNonneg(diff) {
		loStr := renderQuotArith(loNode, idMap, false)
		hiStr := renderQuotArith(hiNode, idMap, false)
		sumExpr, setupLines := emitNatCastPolyNonnegBlock(diff, "")
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
		for _, ln := range setupLines {
			sb.WriteString(ln)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "have _hcast : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := by\n", loStr, hiStr)
		fmt.Fprintf(&sb, "  have _hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %s := by grind\n", hiStr, loStr, sumExpr)
		sb.WriteString("  omega\n")
		sb.WriteString("exact Int.ofNat_le.mp _hcast")
		return sb.String(), true
	}

	// Engine 4B: Symmetric Gap-Cone over `Nat` (2-var `a = b + u`, 3-var `b = c + u, a = c + u + v`).
	if !isInt && (len(order) == 2 || len(order) == 3) && isPolySymmetric(diff) {
		if proof, ok := synthNatSymmetricGapCone(order, loNode, hiNode, diff); ok {
			return proof, true
		}
	}

	// Engine 4C / Engine 5: Exact Rational Gram-SOS Bridge (`SynthesizeSOS` -> Lean 4 `grind`).
	if deg%2 == 0 && len(order) <= 4 {
		if proof, ok := synthSOSLeanProof(order, loNode, hiNode, diff, isInt); ok {
			return proof, true
		}
	}

	return "", false
}

func synthNatSymmetricGapCone(order []string, loNode, hiNode arithNode, diff *ratPoly) (string, bool) {
	if len(order) == 2 {
		gapVars := []string{"_g0", "_u0"}
		g0 := newRatPoly(gapVars)
		g0.setExp([]int{1, 0}, big.NewRat(1, 1))
		u0 := newRatPoly(gapVars)
		u0.setExp([]int{0, 1}, big.NewRat(1, 1))
		// Substitute order[0] = _g0 + _u0, order[1] = _g0 (i.e. order[1] ≤ order[0]).
		gapDiff := substituteRatPoly(diff, gapVars, []*ratPoly{g0.add(u0), g0})
		if !isIntPolyAllNonneg(gapDiff) {
			return "", false
		}
		gapMap := map[string]string{
			order[0]: "(_g0 + _u0)",
			order[1]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)
		sumExpr, setupLines := emitNatCastPolyNonnegBlock(gapDiff, "  ")

		var sb strings.Builder
		fmt.Fprintf(&sb, "have _hord : ∀ _g0 _u0 : Nat, %s ≤ %s := by\n", loGap, hiGap)
		sb.WriteString("  intro _g0 _u0\n")
		for _, ln := range setupLines {
			sb.WriteString(ln)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "  have _hcast : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := by\n", loGap, hiGap)
		fmt.Fprintf(&sb, "    have _hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %s := by grind\n", hiGap, loGap, sumExpr)
		sb.WriteString("    omega\n")
		sb.WriteString("  exact Int.ofNat_le.mp _hcast\n")
		fmt.Fprintf(&sb, "intro %s %s\n", order[0], order[1])
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with _h | _h\n", order[1], order[0])
		fmt.Fprintf(&sb, "· obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _h\n  have _ := _hord %s _u\n  grind\n", order[1])
		fmt.Fprintf(&sb, "· obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _h\n  have _ := _hord %s _u\n  grind", order[0])
		return sb.String(), true
	}

	if len(order) == 3 {
		gapVars := []string{"_g0", "_u0", "_v0"}
		g0 := newRatPoly(gapVars)
		g0.setExp([]int{1, 0, 0}, big.NewRat(1, 1))
		u0 := newRatPoly(gapVars)
		u0.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
		v0 := newRatPoly(gapVars)
		v0.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
		// Substitute order[0] = _g0 + _u0 + _v0, order[1] = _g0 + _u0, order[2] = _g0.
		gapDiff := substituteRatPoly(diff, gapVars, []*ratPoly{g0.add(u0).add(v0), g0.add(u0), g0})
		if !isIntPolyAllNonneg(gapDiff) {
			return "", false
		}
		gapMap := map[string]string{
			order[0]: "(_g0 + _u0 + _v0)",
			order[1]: "(_g0 + _u0)",
			order[2]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)
		sumExpr, setupLines := emitNatCastPolyNonnegBlock(gapDiff, "  ")

		a, b, c := order[0], order[1], order[2]
		var sb strings.Builder
		fmt.Fprintf(&sb, "have _hord : ∀ _g0 _u0 _v0 : Nat, %s ≤ %s := by\n", loGap, hiGap)
		sb.WriteString("  intro _g0 _u0 _v0\n")
		for _, ln := range setupLines {
			sb.WriteString(ln)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "  have _hcast : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := by\n", loGap, hiGap)
		fmt.Fprintf(&sb, "    have _hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %s := by grind\n", hiGap, loGap, sumExpr)
		sb.WriteString("    omega\n")
		sb.WriteString("  exact Int.ofNat_le.mp _hcast\n")
		fmt.Fprintf(&sb, "intro %s %s %s\n", a, b, c)
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with _hba | _hab <;> rcases Nat.le_total %s %s with _hcb | _hbc <;> rcases Nat.le_total %s %s with _hca | _hac\n",
			b, a, c, b, c, a)
		sb.WriteString("all_goals first\n")
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hcb; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hba; have _ := _hord %s _u _v; grind)\n", c)
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hbc; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hca; have _ := _hord %s _u _v; grind)\n", b)
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hca; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hab; have _ := _hord %s _u _v; grind)\n", c)
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hab; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hbc; have _ := _hord %s _u _v; grind)\n", a)
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hba; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hac; have _ := _hord %s _u _v; grind)\n", b)
		fmt.Fprintf(&sb, "  | (obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hac; obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hcb; have _ := _hord %s _u _v; grind)\n", a)
		sb.WriteString("  | omega")
		return sb.String(), true
	}

	return "", false
}

func bigLCM(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(1)
	}
	g := new(big.Int).GCD(nil, nil, a, b)
	return new(big.Int).Mul(new(big.Int).Quo(a, g), b)
}

func formatIntRatPoly(p *ratPoly, varMap map[string]string) string {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "(0 : Int)"
	}
	nv := len(p.vars)
	var sb strings.Builder
	for idx, k := range keys {
		c := p.terms[k]
		num := new(big.Int).Set(c.Num())
		neg := num.Sign() < 0
		absNum := new(big.Int).Abs(num)
		exps := parseMonoKey(k, nv)

		var factors []string
		for i, e := range exps {
			vExpr := p.vars[i]
			if rep, ok := varMap[vExpr]; ok {
				vExpr = rep
			}
			for j := 0; j < e; j++ {
				factors = append(factors, vExpr)
			}
		}

		var termStr string
		if len(factors) == 0 {
			termStr = fmt.Sprintf("(%s : Int)", absNum.String())
		} else {
			monom := strings.Join(factors, " * ")
			if absNum.Cmp(big.NewInt(1)) == 0 {
				termStr = "(" + monom + ")"
			} else {
				termStr = fmt.Sprintf("(%s * (%s))", absNum.String(), monom)
			}
		}

		if idx == 0 {
			if neg {
				sb.WriteString("(-" + termStr + ")")
			} else {
				sb.WriteString(termStr)
			}
		} else {
			if neg {
				sb.WriteString(" - " + termStr)
			} else {
				sb.WriteString(" + " + termStr)
			}
		}
	}
	return sb.String()
}

type intSOSTerm struct {
	weight *big.Int
	poly   *ratPoly
}

func clearSOSTermDenominators(terms []kernel.SOSTerm, vars []string) (scale *big.Int, cleared []intSOSTerm, ok bool) {
	if len(terms) == 0 || len(terms) > 12 {
		return nil, nil, false
	}
	type prep struct {
		w *big.Rat
		q *ratPoly
	}
	prepped := make([]prep, 0, len(terms))
	globalDenom := big.NewInt(1)

	for _, t := range terms {
		c, okC := new(big.Rat).SetString(t.Coeff)
		if !okC || c.Sign() <= 0 {
			return nil, nil, false
		}
		q, err := parseRatPoly(t.Poly, vars)
		if err != nil || len(q.terms) == 0 {
			return nil, nil, false
		}
		dq := big.NewInt(1)
		for _, qc := range q.terms {
			dq = bigLCM(dq, qc.Denom())
		}
		dqRat := new(big.Rat).SetInt(dq)
		qInt := newRatPoly(vars)
		for k, qc := range q.terms {
			qInt.terms[k] = new(big.Rat).Mul(qc, dqRat)
		}
		// Adjusted weight w = c / dq^2 so w * qInt^2 == c * q^2.
		dq2 := new(big.Rat).SetInt(new(big.Int).Mul(dq, dq))
		w := new(big.Rat).Quo(c, dq2)
		globalDenom = bigLCM(globalDenom, w.Denom())
		prepped = append(prepped, prep{w: w, q: qInt})
	}

	if globalDenom.BitLen() > 30 {
		return nil, nil, false
	}

	scaleRat := new(big.Rat).SetInt(globalDenom)
	out := make([]intSOSTerm, 0, len(prepped))
	for _, pr := range prepped {
		wScaled := new(big.Rat).Mul(pr.w, scaleRat)
		if !wScaled.IsInt() || wScaled.Sign() <= 0 {
			return nil, nil, false
		}
		out = append(out, intSOSTerm{
			weight: new(big.Int).Set(wScaled.Num()),
			poly:   pr.q,
		})
	}
	return globalDenom, out, true
}

func newtonDiagonalBasis(p *ratPoly) [][]int {
	nv := len(p.vars)
	var basis [][]int
	for _, k := range sortedMonoKeys(p) {
		c := p.terms[k]
		if c == nil || c.Sign() <= 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		allEven := true
		half := make([]int, nv)
		for i, e := range exps {
			if e%2 != 0 {
				allEven = false
				break
			}
			half[i] = e / 2
		}
		if allEven {
			basis = append(basis, half)
		}
	}
	return basis
}

func synthSOSLeanProof(order []string, loNode, hiNode arithNode, diff *ratPoly, isInt bool) (string, bool) {
	var sosTerms []kernel.SOSTerm

	// Fast Newton-polytope diagonal-support basis (solves sparse forms like 2D/3D Cauchy-Schwarz in <0.1ms).
	if sparseBasis := newtonDiagonalBasis(diff); len(sparseBasis) > 0 && len(sparseBasis) <= 12 {
		constraints := buildGramConstraints(sparseBasis)
		freePairs := collectFreePairs(constraints)
		if terms, ok := trySynthesizeForBound(diff, big.NewRat(0, 1), sparseBasis, constraints, freePairs); ok && len(terms) > 0 {
			sosTerms = terms
		}
	}
	if len(sosTerms) == 0 {
		res := SynthesizeSOS(diff.format(), "0", order)
		if !res.found || len(res.terms) == 0 {
			return "", false
		}
		sosTerms = res.terms
	}
	scale, cleared, ok := clearSOSTermDenominators(sosTerms, order)
	if !ok {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	castMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
		if isInt {
			castMap[v] = v
		} else {
			castMap[v] = fmt.Sprintf("(%s : Int)", v)
		}
	}

	loStr := renderQuotArith(loNode, idMap, isInt)
	hiStr := renderQuotArith(hiNode, idMap, isInt)
	var loInt, hiInt string
	if isInt {
		loInt = loStr
		hiInt = hiStr
	} else {
		loInt = fmt.Sprintf("((%s : Nat) : Int)", loStr)
		hiInt = fmt.Sprintf("((%s : Nat) : Int)", hiStr)
	}

	sumParts := make([]string, len(cleared))
	qExprs := make([]string, len(cleared))
	for i, ct := range cleared {
		qExpr := formatIntRatPoly(ct.poly, castMap)
		qExprs[i] = qExpr
		sq := fmt.Sprintf("((%s) * (%s))", qExpr, qExpr)
		if ct.weight.Cmp(big.NewInt(1)) == 0 {
			sumParts[i] = sq
		} else {
			sumParts[i] = fmt.Sprintf("(%s * %s)", ct.weight.String(), sq)
		}
	}

	lhsScaled := fmt.Sprintf("(%s - %s)", hiInt, loInt)
	if scale.Cmp(big.NewInt(1)) != 0 {
		lhsScaled = fmt.Sprintf("(%s * (%s - %s))", scale.String(), hiInt, loInt)
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	sb.WriteString("have _hsq : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n")
	sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
	sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
	fmt.Fprintf(&sb, "have _hid : %s = %s := by grind\n", lhsScaled, strings.Join(sumParts, " + "))
	for i, qExpr := range qExprs {
		fmt.Fprintf(&sb, "have _s%d := _hsq (%s)\n", i, qExpr)
	}
	if isInt {
		sb.WriteString("omega")
	} else {
		fmt.Fprintf(&sb, "have _hcast : %s ≤ %s := by omega\n", loInt, hiInt)
		sb.WriteString("exact Int.ofNat_le.mp _hcast")
	}
	return sb.String(), true
}

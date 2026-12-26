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
//   - Symmetric 2-, 3-, 4-, and 5-variable Gap-Cone polynomial inequalities over `Nat`
//     (Muirhead / AM-GM / Cubic / Schur / Quartic / Quintic / Power-Mean cones)
//   - Asymmetric 2-variable Gap-Cone polynomial inequalities over `Nat`
//     (weighted AM-GM, discrete Young inequalities where both order branches are nonnegative)
//   - Cyclic 3-variable Min-Anchor Cone polynomial inequalities over `Nat`
//     (Nesbitt, asymmetric cyclic cubic/quartic inequalities)
//   - Positive- and ordering-hypothesis guarded `Nat` polynomial inequalities
//     (`0 < a → ...`, `1 ≤ a → ...`, `b ≤ a → ...`)
//   - Exact rational Gram-matrix Sum-of-Squares (SOS) inequalities over `Int` and `Nat`
//     up to 8 variables via connected-component Newton-diagonal sparse decomposition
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
	if nv < 2 || nv > 5 {
		return false
	}
	// Check invariance under adjacent transpositions (0,1), (1,2), (2,3), (3,4) — generates S_2..S_5.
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
	for i := 0; i < nv-1; i++ {
		if !checkSwap(i, i+1) {
			return false
		}
	}
	return true
}

// isPolyCyclic3 reports whether a 3-variable polynomial is invariant under the
// cyclic shift (a, b, c) -> (b, c, a), which generates C_3.
func isPolyCyclic3(p *ratPoly) bool {
	if len(p.vars) != 3 {
		return false
	}
	for k, c := range p.terms {
		exps := parseMonoKey(k, 3)
		// Replacing (a,b,c) with (b,c,a) maps a^e0 * b^e1 * c^e2 to b^e0 * c^e1 * a^e2 = a^e2 * b^e0 * c^e1.
		shifted := []int{exps[2], exps[0], exps[1]}
		c2, ok := p.terms[monoKey(shifted)]
		if !ok || c.Cmp(c2) != 0 {
			return false
		}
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

func freshLocalName(base string, used map[string]bool) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for i := 0; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func indentBlock(s, prefix string) string {
	lines := strings.Split(s, "\n")
	for i, ln := range lines {
		if ln != "" {
			lines[i] = prefix + ln
		}
	}
	return strings.Join(lines, "\n")
}

// emitNatCastPolyNonnegProof emits a clean-context Lean 4 tactic block proving
// `loGap ≤ hiGap` from a nonnegative integer polynomial `p = hiGap - loGap` over
// Nat variables `p.vars`. Using multivariate Horner factorization shrinks AST
// size and elaboration cost (~4x on 5-var degree-5 polynomials), running
// `grind only` BEFORE introducing nonnegativity hypotheses keeps grind's local
// context minimal, and nonnegativity is assembled directly in term mode via
// `Int.add_nonneg` / `Int.mul_nonneg` / `Int.natCast_nonneg` with zero `omega`
// atom blowup.
func emitNatCastPolyNonnegProof(p *ratPoly, loGap, hiGap, indent string) string {
	used := make(map[string]bool, 3*len(p.vars)+4)
	for _, v := range p.vars {
		used[v] = true
	}
	hid := freshLocalName("_hid", used)

	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		var sb strings.Builder
		fmt.Fprintf(&sb, "%shave %s : ((%s : Nat) : Int) - ((%s : Nat) : Int) = (0 : Int) := by grind only\n", indent, hid, hiGap, loGap)
		fmt.Fprintf(&sb, "%sexact Int.ofNat_le.mp (Int.sub_nonneg.mp (%s.symm ▸ Int.le_refl (0 : Int)))", indent, hid)
		return sb.String()
	}

	nv := len(p.vars)
	varUsed := make([]bool, nv)
	castNames := make([]string, nv)
	hnNames := make([]string, nv)
	for i := 0; i < nv; i++ {
		castNames[i] = freshLocalName(fmt.Sprintf("_c%d", i), used)
		hnNames[i] = freshLocalName(fmt.Sprintf("_hn%d", i), used)
	}

	type polyTerm struct {
		exps  []int
		coeff *big.Int
	}
	allTerms := make([]polyTerm, 0, len(keys))
	for _, k := range keys {
		c := p.terms[k]
		allTerms = append(allTerms, polyTerm{
			exps:  parseMonoKey(k, nv),
			coeff: new(big.Int).Set(c.Num()),
		})
	}

	var buildHorner func(ts []polyTerm, vi int) (expr string, proof string, isOne bool)
	buildHorner = func(ts []polyTerm, vi int) (string, string, bool) {
		if vi == nv {
			c := ts[0].coeff
			return fmt.Sprintf("(%s : Int)", c.String()), fmt.Sprintf("(Int.natCast_nonneg %s)", c.String()), c.Cmp(big.NewInt(1)) == 0
		}
		byExp := make(map[int][]polyTerm)
		var expsList []int
		for _, t := range ts {
			e := t.exps[vi]
			if _, ok := byExp[e]; !ok {
				expsList = append(expsList, e)
			}
			byExp[e] = append(byExp[e], t)
		}
		sort.Ints(expsList)
		if len(expsList) == 1 && expsList[0] == 0 {
			return buildHorner(ts, vi+1)
		}
		varUsed[vi] = true
		vExpr := castNames[vi]
		vProof := hnNames[vi]

		mulPow := func(e, pr string, one bool, k int) (string, string, bool) {
			if k == 0 {
				return e, pr, one
			}
			if one {
				e, pr, one = vExpr, vProof, false
				k--
			}
			for j := 0; j < k; j++ {
				e = fmt.Sprintf("(%s * %s)", vExpr, e)
				pr = fmt.Sprintf("(Int.mul_nonneg %s %s)", vProof, pr)
			}
			return e, pr, false
		}

		last := len(expsList) - 1
		accE, accP, accOne := buildHorner(byExp[expsList[last]], vi+1)
		for idx := last - 1; idx >= 0; idx-- {
			delta := expsList[idx+1] - expsList[idx]
			accE, accP, _ = mulPow(accE, accP, accOne, delta)
			subE, subP, _ := buildHorner(byExp[expsList[idx]], vi+1)
			accE = fmt.Sprintf("(%s + %s)", subE, accE)
			accP = fmt.Sprintf("(Int.add_nonneg %s %s)", subP, accP)
			accOne = false
		}
		if expsList[0] > 0 {
			accE, accP, accOne = mulPow(accE, accP, accOne, expsList[0])
		}
		return accE, accP, accOne
	}

	sumExpr, sumProof, _ := buildHorner(allTerms, 0)

	var sb strings.Builder
	for i, v := range p.vars {
		if varUsed[i] {
			fmt.Fprintf(&sb, "%slet %s : Int := (%s : Int)\n", indent, castNames[i], v)
		}
	}
	fmt.Fprintf(&sb, "%shave %s : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %s := by grind only\n", indent, hid, hiGap, loGap, sumExpr)
	for i, v := range p.vars {
		if varUsed[i] {
			fmt.Fprintf(&sb, "%shave %s : (0 : Int) ≤ %s := Int.natCast_nonneg %s\n", indent, hnNames[i], castNames[i], v)
		}
	}
	fmt.Fprintf(&sb, "%sexact Int.ofNat_le.mp (Int.sub_nonneg.mp (%s.symm ▸ %s))", indent, hid, sumProof)
	return sb.String()
}

// emitNatPermInvariantLemma emits a helper lemma proving
// `∀ x0 ... xk : Nat, P (perm(x)) → P x` from polynomial invariance of `hi - lo`
// over `Int` via a single clean-context `grind only` call on raw variables.
func emitNatPermInvariantLemma(lemmaName, predName string, vars, permVars []string, loNode, hiNode arithNode, order []string, indent string) string {
	varMap := make(map[string]string, len(order))
	permMap := make(map[string]string, len(order))
	for i, v := range order {
		varMap[v] = vars[i]
		permMap[v] = permVars[i]
	}
	loV := renderQuotArith(loNode, varMap, false)
	hiV := renderQuotArith(hiNode, varMap, false)
	loP := renderQuotArith(loNode, permMap, false)
	hiP := renderQuotArith(hiNode, permMap, false)

	varList := strings.Join(vars, " ")
	permList := strings.Join(permVars, " ")
	var sb strings.Builder
	fmt.Fprintf(&sb, "%shave %s : ∀ %s : Nat, %s %s → %s %s := by\n", indent, lemmaName, varList, predName, permList, predName, varList)
	fmt.Fprintf(&sb, "%s  intro %s\n", indent, varList)
	fmt.Fprintf(&sb, "%s  have _hi : ((%s : Nat) : Int) - ((%s : Nat) : Int) = ((%s : Nat) : Int) - ((%s : Nat) : Int) := by grind only\n", indent, hiV, loV, hiP, loP)
	fmt.Fprintf(&sb, "%s  intro _hs\n", indent)
	fmt.Fprintf(&sb, "%s  exact Int.ofNat_le.mp (Int.sub_nonneg.mp (_hi.symm ▸ Int.sub_nonneg.mpr (Int.ofNat_le.mpr _hs)))\n", indent)
	return sb.String()
}

// ============================================================================
// Nat Bound Hypothesis Peeling & Substitution (e.g. `1 ≤ a`, `0 < a`, `b ≤ a`)
// ============================================================================

type natBoundHyp struct {
	hypName   string
	targetVar string
	loNode    arithNode
	strict    bool // `<` or `>` (adds 1 via Nat.succ_le_of_lt)
	neZero    bool // `v ≠ 0` or `0 ≠ v`
	flipNe    bool // true when `0 ≠ v`
	isConst   bool // true when loNode has no variable occurrences
	constEff  *big.Int
	origIdx   int
}

func arithNodeContainsVar(node arithNode, target string) bool {
	switch n := node.(type) {
	case varRef:
		return n.name == target
	case negArith:
		return arithNodeContainsVar(n.sub, target)
	case binArith:
		return arithNodeContainsVar(n.left, target) || arithNodeContainsVar(n.right, target)
	default:
		return false
	}
}

func arithNodeHasAnyVar(node arithNode) bool {
	switch n := node.(type) {
	case varRef:
		return true
	case negArith:
		return arithNodeHasAnyVar(n.sub)
	case binArith:
		return arithNodeHasAnyVar(n.left) || arithNodeHasAnyVar(n.right)
	default:
		return false
	}
}

func substArithNode(node arithNode, m map[string]arithNode) arithNode {
	switch n := node.(type) {
	case varRef:
		if rep, ok := m[n.name]; ok {
			return rep
		}
		return n
	case negArith:
		return negArith{sub: substArithNode(n.sub, m)}
	case binArith:
		return binArith{
			op:     n.op,
			left:   substArithNode(n.left, m),
			right:  substArithNode(n.right, m),
			signed: n.signed,
		}
	default:
		return node
	}
}

func substSingleVar(node arithNode, target string, rep arithNode) arithNode {
	switch n := node.(type) {
	case varRef:
		if n.name == target {
			return rep
		}
		return n
	case negArith:
		return negArith{sub: substSingleVar(n.sub, target, rep)}
	case binArith:
		return binArith{
			op:     n.op,
			left:   substSingleVar(n.left, target, rep),
			right:  substSingleVar(n.right, target, rep),
			signed: n.signed,
		}
	default:
		return node
	}
}

func parseSingleNatBoundHyp(cmp cmpProp, hypName string, order []string, orderSet map[string]bool, idx int) (natBoundHyp, bool) {
	var lo arithNode
	var target string
	var strict, neZero, flipNe bool

	switch cmp.op {
	case tokLe:
		v, ok := cmp.right.(varRef)
		if !ok || !orderSet[v.name] {
			return natBoundHyp{}, false
		}
		lo, target = cmp.left, v.name
	case tokGe:
		v, ok := cmp.left.(varRef)
		if !ok || !orderSet[v.name] {
			return natBoundHyp{}, false
		}
		lo, target = cmp.right, v.name
	case tokLt:
		v, ok := cmp.right.(varRef)
		if !ok || !orderSet[v.name] {
			return natBoundHyp{}, false
		}
		lo, target, strict = cmp.left, v.name, true
	case tokGt:
		v, ok := cmp.left.(varRef)
		if !ok || !orderSet[v.name] {
			return natBoundHyp{}, false
		}
		lo, target, strict = cmp.right, v.name, true
	case tokNeq:
		if v, ok := cmp.left.(varRef); ok && orderSet[v.name] {
			if lit, okZ := cmp.right.(intLit); okZ && lit.val.Sign() == 0 {
				lo, target, strict, neZero = intLit{val: big.NewInt(0)}, v.name, true, true
			} else {
				return natBoundHyp{}, false
			}
		} else if v, ok := cmp.right.(varRef); ok && orderSet[v.name] {
			if lit, okZ := cmp.left.(intLit); okZ && lit.val.Sign() == 0 {
				lo, target, strict, neZero, flipNe = intLit{val: big.NewInt(0)}, v.name, true, true, true
			} else {
				return natBoundHyp{}, false
			}
		} else {
			return natBoundHyp{}, false
		}
	default:
		return natBoundHyp{}, false
	}

	if arithNodeContainsVar(lo, target) {
		return natBoundHyp{}, false
	}
	if _, ok := arithToRatPoly(lo, order); !ok {
		return natBoundHyp{}, false
	}

	isConst := !arithNodeHasAnyVar(lo)
	var constEff *big.Int
	if isConst {
		val, err := lo.eval(map[string]*big.Int{})
		if err != nil || val.Sign() < 0 {
			return natBoundHyp{}, false
		}
		constEff = new(big.Int).Set(val)
		if strict {
			constEff.Add(constEff, big.NewInt(1))
		}
	}

	return natBoundHyp{
		hypName:   hypName,
		targetVar: target,
		loNode:    lo,
		strict:    strict,
		neZero:    neZero,
		flipNe:    flipNe,
		isConst:   isConst,
		constEff:  constEff,
		origIdx:   idx,
	}, true
}

func peelNatBoundHyps(body propNode, order []string, used map[string]bool) (topHypNames []string, rcasesLines []string, bounds []natBoundHyp, conc cmpProp, ok bool) {
	var rawHyps []propNode
	cur := body
	for {
		bp, isImp := cur.(binProp)
		if !isImp || bp.op != tokArrow {
			break
		}
		rawHyps = append(rawHyps, bp.left)
		cur = bp.right
	}
	c, isCmp := cur.(cmpProp)
	if !isCmp {
		return nil, nil, nil, cmpProp{}, false
	}
	if len(rawHyps) == 0 {
		return nil, nil, nil, c, true
	}

	orderSet := make(map[string]bool, len(order))
	for _, v := range order {
		orderSet[v] = true
	}

	var flatten func(node propNode, name string) bool
	flatten = func(node propNode, name string) bool {
		if bp, isBin := node.(binProp); isBin && bp.op == tokAnd {
			leftName := freshLocalName(name+"_l", used)
			rightName := freshLocalName(name+"_r", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, leftName, rightName))
			return flatten(bp.left, leftName) && flatten(bp.right, rightName)
		}
		hCmp, isHCmp := node.(cmpProp)
		if !isHCmp {
			return false
		}
		b, valid := parseSingleNatBoundHyp(hCmp, name, order, orderSet, len(bounds))
		if !valid {
			return false
		}
		bounds = append(bounds, b)
		return true
	}

	for i, h := range rawHyps {
		hName := freshLocalName(fmt.Sprintf("_h%d", i), used)
		topHypNames = append(topHypNames, hName)
		if !flatten(h, hName) {
			return nil, nil, nil, cmpProp{}, false
		}
	}
	return topHypNames, rcasesLines, bounds, c, true
}

type natHypSubstPlan struct {
	activeVars []string
	exprMap    map[string]arithNode
	substLines []string
	hadSkipped bool
}

func applyNatBoundHyps(order []string, bounds []natBoundHyp, baseUsed map[string]bool, varFirst bool) natHypSubstPlan {
	ordered := make([]natBoundHyp, len(bounds))
	copy(ordered, bounds)
	sort.SliceStable(ordered, func(i, j int) bool {
		a, b := ordered[i], ordered[j]
		if a.isConst != b.isConst {
			if varFirst {
				return !a.isConst
			}
			return a.isConst
		}
		if a.isConst && b.isConst {
			if cmp := a.constEff.Cmp(b.constEff); cmp != 0 {
				return cmp > 0 // strongest constant lower bound first
			}
		}
		return a.origIdx < b.origIdx
	})

	used := make(map[string]bool, len(baseUsed)+len(ordered))
	for k, v := range baseUsed {
		used[k] = v
	}

	exprMap := make(map[string]arithNode, len(order))
	activeVars := make([]string, len(order))
	for i, v := range order {
		exprMap[v] = varRef{name: v}
		activeVars[i] = v
	}
	substituted := make(map[string]bool, len(order))
	var substLines []string
	hadSkipped := false

	for _, b := range ordered {
		// Skip trivial `0 ≤ v`.
		if !b.strict && !b.neZero && b.isConst && b.constEff.Sign() == 0 {
			continue
		}
		if substituted[b.targetVar] {
			hadSkipped = true
			continue
		}
		curLo := substArithNode(b.loNode, exprMap)
		if arithNodeContainsVar(curLo, b.targetVar) {
			hadSkipped = true
			continue
		}

		sName := freshLocalName("_s", used)
		var tacticLine string
		var repNode arithNode
		if b.neZero {
			if b.flipNe {
				tacticLine = fmt.Sprintf("obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ne.symm %s)))", sName, b.hypName)
			} else {
				tacticLine = fmt.Sprintf("obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero %s))", sName, b.hypName)
			}
			repNode = binArith{op: tokPlus, left: intLit{val: big.NewInt(1)}, right: varRef{name: sName}}
		} else if b.strict {
			tacticLine = fmt.Sprintf("obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt %s)", sName, b.hypName)
			var succLo arithNode
			if lit, okLit := curLo.(intLit); okLit {
				succLo = intLit{val: new(big.Int).Add(lit.val, big.NewInt(1))}
			} else {
				succLo = binArith{op: tokPlus, left: curLo, right: intLit{val: big.NewInt(1)}}
			}
			repNode = binArith{op: tokPlus, left: succLo, right: varRef{name: sName}}
		} else {
			tacticLine = fmt.Sprintf("obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s", sName, b.hypName)
			repNode = binArith{op: tokPlus, left: curLo, right: varRef{name: sName}}
		}

		for k, node := range exprMap {
			exprMap[k] = substSingleVar(node, b.targetVar, repNode)
		}
		substituted[b.targetVar] = true
		for i, av := range activeVars {
			if av == b.targetVar {
				activeVars[i] = sName
				break
			}
		}
		substLines = append(substLines, tacticLine)
	}

	return natHypSubstPlan{
		activeVars: activeVars,
		exprMap:    exprMap,
		substLines: substLines,
		hadSkipped: hadSkipped,
	}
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
	if err != nil || len(order) == 0 || len(order) > 8 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	baseUsed := make(map[string]bool, len(order)+8)
	for _, v := range order {
		baseUsed[v] = true
	}

	// Unquantified signed Int path (no hypothesis peeling for Int).
	if isInt {
		cmp, ok := body.(cmpProp)
		if !ok {
			return "", false
		}
		pL, okL := arithToRatPoly(cmp.left, order)
		pR, okR := arithToRatPoly(cmp.right, order)
		if !okL || !okR {
			return "", false
		}
		if cmp.op == tokEq {
			if len(pR.sub(pL).terms) != 0 {
				return "", false
			}
			if pL.totalDegree() < 2 && pR.totalDegree() < 2 {
				return "", false
			}
			return fmt.Sprintf("intro %s\ngrind", strings.Join(order, " ")), true
		}
		var loNode, hiNode arithNode
		var pLo, pHi *ratPoly
		switch cmp.op {
		case tokLe:
			loNode, hiNode, pLo, pHi = cmp.left, cmp.right, pL, pR
		case tokGe:
			loNode, hiNode, pLo, pHi = cmp.right, cmp.left, pR, pL
		default:
			return "", false
		}
		return synthPolyInequalityCore(order, loNode, hiNode, pLo, pHi, true)
	}

	// Nat path: peel any leading simple bound/ordering hypotheses (`1 ≤ a`, `0 < a`, `b ≤ a`, conjunctions).
	topHypNames, rcasesLines, bounds, cmp, ok := peelNatBoundHyps(body, order, baseUsed)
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
		if len(topHypNames) > 0 {
			return "", false
		}
		diff := pR.sub(pL)
		if len(diff.terms) != 0 {
			return "", false
		}
		// Keep linear deg<=1 identities for `omega`/escalation tests.
		if pL.totalDegree() < 2 && pR.totalDegree() < 2 {
			return "", false
		}
		lStr := renderQuotArith(cmp.left, idMap, false)
		rStr := renderQuotArith(cmp.right, idMap, false)
		return fmt.Sprintf("intro %s\nhave _hc : ((%s : Nat) : Int) = ((%s : Nat) : Int) := by grind\nexact Int.ofNat.inj _hc",
			strings.Join(order, " "), lStr, rStr), true
	}

	// Normalize Nat inequalities to `loNode ≤ hiNode` (`diff = hi - lo ≥ 0`).
	// Strict Nat inequalities `a < b` / `b > a` are definitionally `a + 1 ≤ b`.
	var loNode, hiNode arithNode
	switch cmp.op {
	case tokLe:
		loNode, hiNode = cmp.left, cmp.right
	case tokGe:
		loNode, hiNode = cmp.right, cmp.left
	case tokLt:
		loNode = binArith{op: tokPlus, left: cmp.left, right: intLit{val: big.NewInt(1)}}
		hiNode = cmp.right
	case tokGt:
		loNode = binArith{op: tokPlus, left: cmp.right, right: intLit{val: big.NewInt(1)}}
		hiNode = cmp.left
	default:
		return "", false
	}

	pLoOrig, okLo := arithToRatPoly(loNode, order)
	pHiOrig, okHi := arithToRatPoly(hiNode, order)
	if !okLo || !okHi {
		return "", false
	}
	// Keep purely linear inequalities (deg < 2 on both sides) for `omega`/escalation.
	if pLoOrig.totalDegree() < 2 && pHiOrig.totalDegree() < 2 {
		return "", false
	}

	// No leading hypotheses: dispatch directly.
	if len(topHypNames) == 0 {
		return synthPolyInequalityCore(order, loNode, hiNode, pLoOrig, pHiOrig, false)
	}

	// Leading Nat bound hypotheses present: build candidate substitution plans
	// (var-bounds-first, optional const-bounds-first if conflicts occurred, and
	// fallback unsubstituted plan) and wrap the winning inner proof via `have _hmain`.
	plans := make([]natHypSubstPlan, 0, 3)
	pVarFirst := applyNatBoundHyps(order, bounds, baseUsed, true)
	plans = append(plans, pVarFirst)
	if pVarFirst.hadSkipped {
		plans = append(plans, applyNatBoundHyps(order, bounds, baseUsed, false))
	}
	if len(pVarFirst.substLines) > 0 {
		identityMap := make(map[string]arithNode, len(order))
		for _, v := range order {
			identityMap[v] = varRef{name: v}
		}
		plans = append(plans, natHypSubstPlan{
			activeVars: append([]string(nil), order...),
			exprMap:    identityMap,
		})
	}

	for _, plan := range plans {
		subLo := substArithNode(loNode, plan.exprMap)
		subHi := substArithNode(hiNode, plan.exprMap)
		pLoSub, okLS := arithToRatPoly(subLo, plan.activeVars)
		pHiSub, okHS := arithToRatPoly(subHi, plan.activeVars)
		if !okLS || !okHS {
			continue
		}
		innerProof, okInner := synthPolyInequalityCore(plan.activeVars, subLo, subHi, pLoSub, pHiSub, false)
		if !okInner {
			continue
		}

		subIdMap := make(map[string]string, len(plan.activeVars))
		for _, v := range plan.activeVars {
			subIdMap[v] = v
		}
		loSubStr := renderQuotArith(subLo, subIdMap, false)
		hiSubStr := renderQuotArith(subHi, subIdMap, false)
		hMain := freshLocalName("_hmain", baseUsed)

		var sb strings.Builder
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ≤ %s := by\n", hMain, strings.Join(plan.activeVars, " "), loSubStr, hiSubStr)
		sb.WriteString(indentBlock(innerProof, "  "))
		sb.WriteByte('\n')
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
		for _, rc := range rcasesLines {
			sb.WriteString(rc)
			sb.WriteByte('\n')
		}
		for _, sl := range plan.substLines {
			sb.WriteString(sl)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "exact %s %s", hMain, strings.Join(plan.activeVars, " "))
		return sb.String(), true
	}

	return "", false
}

func synthPolyInequalityCore(order []string, loNode, hiNode arithNode, pLo, pHi *ratPoly, isInt bool) (string, bool) {
	// Keep purely linear claims (deg < 2 on both sides) for `omega`/escalation.
	if pLo.totalDegree() < 2 && pHi.totalDegree() < 2 {
		return "", false
	}

	diff := pHi.sub(pLo)
	deg := diff.totalDegree()
	if deg > 6 {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}

	// Engine 4A: Direct Nonnegative-Cone over `Nat`.
	if !isInt && isIntPolyAllNonneg(diff) {
		loStr := renderQuotArith(loNode, idMap, false)
		hiStr := renderQuotArith(hiNode, idMap, false)
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
		sb.WriteString(emitNatCastPolyNonnegProof(diff, loStr, hiStr, ""))
		return sb.String(), true
	}

	// Engine 4B: Symmetric Gap-Cone over `Nat` (2-, 3-, 4-, and 5-var with sorting-network dispatch).
	if !isInt && len(order) >= 2 && len(order) <= 5 && isPolySymmetric(diff) {
		if proof, ok := synthNatSymmetricGapCone(order, loNode, hiNode, diff); ok {
			return proof, true
		}
	}

	// Engine 4B-Asym2: Asymmetric 2-Variable Gap-Cone over `Nat` (both order branches nonnegative).
	if !isInt && len(order) == 2 {
		if proof, ok := synthNatAsymmetric2GapCone(order, loNode, hiNode, diff); ok {
			return proof, true
		}
	}

	// Engine 4B-Cyc: Cyclic 3-Variable Min-Anchor Cone over `Nat` (3 cyclic cases, direct or u/v split).
	if !isInt && len(order) == 3 && isPolyCyclic3(diff) {
		if proof, ok := synthNatCyclic3GapCone(order, loNode, hiNode, diff); ok {
			return proof, true
		}
	}

	// Engine 4C / Engine 5: Exact Rational Gram-SOS Bridge (`SynthesizeSOS` -> Lean 4 `grind`).
	if deg >= 2 && deg <= 4 && deg%2 == 0 && len(order) <= 8 {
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

		pVars := []string{"_x0", "_x1"}
		pMap := map[string]string{order[0]: "_x0", order[1]: "_x1"}
		loP := renderQuotArith(loNode, pMap, false)
		hiP := renderQuotArith(hiNode, pMap, false)

		gapMap := map[string]string{
			order[0]: "(_g0 + _u0)",
			order[1]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)

		used := map[string]bool{order[0]: true, order[1]: true}
		hVar := freshLocalName("_h", used)
		uVar := freshLocalName("_u", used)

		var sb strings.Builder
		fmt.Fprintf(&sb, "let _P : Nat → Nat → Prop := fun _x0 _x1 => %s ≤ %s\n", loP, hiP)
		sb.WriteString("have _hord : ∀ _g0 _u0 : Nat, _P (_g0 + _u0) _g0 := by\n")
		sb.WriteString("  intro _g0 _u0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapDiff, loGap, hiGap, "  "))
		sb.WriteByte('\n')
		sb.WriteString(emitNatPermInvariantLemma("_hsw01", "_P", pVars, []string{"_x1", "_x0"}, loNode, hiNode, order, ""))
		fmt.Fprintf(&sb, "intro %s %s\n", order[0], order[1])
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", order[1], order[0], hVar, hVar)
		fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact _hord %s %s\n", uVar, hVar, order[1], uVar)
		fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact _hsw01 _ _ (_hord %s %s)", uVar, hVar, order[0], uVar)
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

		pVars := []string{"_x0", "_x1", "_x2"}
		pMap := map[string]string{order[0]: "_x0", order[1]: "_x1", order[2]: "_x2"}
		loP := renderQuotArith(loNode, pMap, false)
		hiP := renderQuotArith(hiNode, pMap, false)

		gapMap := map[string]string{
			order[0]: "(_g0 + _u0 + _v0)",
			order[1]: "(_g0 + _u0)",
			order[2]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)

		a, b, c := order[0], order[1], order[2]
		used := map[string]bool{a: true, b: true, c: true}
		hba := freshLocalName("_hba", used)
		hab := freshLocalName("_hab", used)

		var sb strings.Builder
		fmt.Fprintf(&sb, "let _P : Nat → Nat → Nat → Prop := fun _x0 _x1 _x2 => %s ≤ %s\n", loP, hiP)
		sb.WriteString("have _hord : ∀ _g0 _u0 _v0 : Nat, _P (_g0 + _u0 + _v0) (_g0 + _u0) _g0 := by\n")
		sb.WriteString("  intro _g0 _u0 _v0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapDiff, loGap, hiGap, "  "))
		sb.WriteByte('\n')
		sb.WriteString(emitNatPermInvariantLemma("_hsw01", "_P", pVars, []string{"_x1", "_x0", "_x2"}, loNode, hiNode, order, ""))
		sb.WriteString(emitNatPermInvariantLemma("_hrot3", "_P", pVars, []string{"_x1", "_x2", "_x0"}, loNode, hiNode, order, ""))
		sb.WriteString("have _hsw12 : ∀ _x0 _x1 _x2 : Nat, _P _x0 _x2 _x1 → _P _x0 _x1 _x2 :=\n")
		sb.WriteString("  fun _x0 _x1 _x2 _hs => _hsw01 _x0 _x1 _x2 (_hrot3 _x1 _x0 _x2 _hs)\n")
		sb.WriteString("have _hsort : ∀ _a _b _c : Nat, _c ≤ _b → _b ≤ _a → _P _a _b _c := by\n")
		sb.WriteString("  intro _a _b _c _hcb _hba\n")
		sb.WriteString("  obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hcb\n")
		sb.WriteString("  obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hba\n")
		sb.WriteString("  exact _hord _c _u _v\n")
		sb.WriteString("have _hins3 : ∀ _a _b _c : Nat, _b ≤ _a → _P _a _b _c := by\n")
		sb.WriteString("  intro _a _b _c _hba\n")
		sb.WriteString("  rcases Nat.le_total _c _b with _hcb | _hbc\n")
		sb.WriteString("  · exact _hsort _a _b _c _hcb _hba\n")
		sb.WriteString("  · rcases Nat.le_total _c _a with _hca | _hac\n")
		sb.WriteString("    · exact _hsw12 _a _b _c (_hsort _a _c _b _hbc _hca)\n")
		sb.WriteString("    · exact _hsw12 _a _b _c (_hsw01 _a _c _b (_hsort _c _a _b _hba _hac))\n")
		fmt.Fprintf(&sb, "intro %s %s %s\n", a, b, c)
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", b, a, hba, hab)
		fmt.Fprintf(&sb, "· exact _hins3 %s %s %s %s\n", a, b, c, hba)
		fmt.Fprintf(&sb, "· exact _hsw01 %s %s %s (_hins3 %s %s %s %s)", a, b, c, b, a, c, hab)
		return sb.String(), true
	}

	if len(order) == 4 {
		gapVars := []string{"_g0", "_u0", "_v0", "_w0"}
		g0 := newRatPoly(gapVars)
		g0.setExp([]int{1, 0, 0, 0}, big.NewRat(1, 1))
		u0 := newRatPoly(gapVars)
		u0.setExp([]int{0, 1, 0, 0}, big.NewRat(1, 1))
		v0 := newRatPoly(gapVars)
		v0.setExp([]int{0, 0, 1, 0}, big.NewRat(1, 1))
		w0 := newRatPoly(gapVars)
		w0.setExp([]int{0, 0, 0, 1}, big.NewRat(1, 1))
		// Substitute order[0] = d+u+v+w, order[1] = d+u+v, order[2] = d+u, order[3] = d.
		cP := g0.add(u0)
		bP := cP.add(v0)
		aP := bP.add(w0)
		gapDiff := substituteRatPoly(diff, gapVars, []*ratPoly{aP, bP, cP, g0})
		if !isIntPolyAllNonneg(gapDiff) {
			return "", false
		}

		pVars := []string{"_x0", "_x1", "_x2", "_x3"}
		pMap := map[string]string{order[0]: "_x0", order[1]: "_x1", order[2]: "_x2", order[3]: "_x3"}
		loP := renderQuotArith(loNode, pMap, false)
		hiP := renderQuotArith(hiNode, pMap, false)

		gapMap := map[string]string{
			order[0]: "(_g0 + _u0 + _v0 + _w0)",
			order[1]: "(_g0 + _u0 + _v0)",
			order[2]: "(_g0 + _u0)",
			order[3]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)

		a, b, c, d := order[0], order[1], order[2], order[3]
		used := map[string]bool{a: true, b: true, c: true, d: true}
		hba := freshLocalName("_hba", used)
		hab := freshLocalName("_hab", used)

		// Dispatch all 24 permutations via a linear-depth 4-element insertion sorting
		// network built from just 2 S_4 generators (`_hsw01` and `_hrot4`), avoiding
		// 24 duplicated `grind` proofs.
		var sb strings.Builder
		fmt.Fprintf(&sb, "let _P : Nat → Nat → Nat → Nat → Prop := fun _x0 _x1 _x2 _x3 => %s ≤ %s\n", loP, hiP)
		sb.WriteString("have _hord : ∀ _g0 _u0 _v0 _w0 : Nat, _P (_g0 + _u0 + _v0 + _w0) (_g0 + _u0 + _v0) (_g0 + _u0) _g0 := by\n")
		sb.WriteString("  intro _g0 _u0 _v0 _w0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapDiff, loGap, hiGap, "  "))
		sb.WriteByte('\n')
		sb.WriteString(emitNatPermInvariantLemma("_hsw01", "_P", pVars, []string{"_x1", "_x0", "_x2", "_x3"}, loNode, hiNode, order, ""))
		sb.WriteString(emitNatPermInvariantLemma("_hrot4", "_P", pVars, []string{"_x1", "_x2", "_x3", "_x0"}, loNode, hiNode, order, ""))
		sb.WriteString("have _hsw12 : ∀ _x0 _x1 _x2 _x3 : Nat, _P _x0 _x2 _x1 _x3 → _P _x0 _x1 _x2 _x3 :=\n")
		sb.WriteString("  fun _x0 _x1 _x2 _x3 _hs => _hrot4 _x0 _x1 _x2 _x3 (_hsw01 _x1 _x2 _x3 _x0 (_hrot4 _x2 _x1 _x3 _x0 (_hrot4 _x1 _x3 _x0 _x2 (_hrot4 _x3 _x0 _x2 _x1 _hs))))\n")
		sb.WriteString("have _hsw23 : ∀ _x0 _x1 _x2 _x3 : Nat, _P _x0 _x1 _x3 _x2 → _P _x0 _x1 _x2 _x3 :=\n")
		sb.WriteString("  fun _x0 _x1 _x2 _x3 _hs => _hrot4 _x0 _x1 _x2 _x3 (_hrot4 _x1 _x2 _x3 _x0 (_hsw01 _x2 _x3 _x0 _x1 (_hrot4 _x3 _x2 _x0 _x1 (_hrot4 _x2 _x0 _x1 _x3 _hs))))\n")
		sb.WriteString("have _hsort : ∀ _a _b _c _d : Nat, _d ≤ _c → _c ≤ _b → _b ≤ _a → _P _a _b _c _d := by\n")
		sb.WriteString("  intro _a _b _c _d _hdc _hcb _hba\n")
		sb.WriteString("  obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hdc\n")
		sb.WriteString("  obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hcb\n")
		sb.WriteString("  obtain ⟨_w, rfl⟩ := Nat.exists_eq_add_of_le _hba\n")
		sb.WriteString("  exact _hord _d _u _v _w\n")
		sb.WriteString("have _hins4 : ∀ _a _b _c _d : Nat, _c ≤ _b → _b ≤ _a → _P _a _b _c _d := by\n")
		sb.WriteString("  intro _a _b _c _d _hcb _hba\n")
		sb.WriteString("  rcases Nat.le_total _d _c with _hdc | _hcd\n")
		sb.WriteString("  · exact _hsort _a _b _c _d _hdc _hcb _hba\n")
		sb.WriteString("  · rcases Nat.le_total _d _b with _hdb | _hbd\n")
		sb.WriteString("    · exact _hsw23 _a _b _c _d (_hsort _a _b _d _c _hcd _hdb _hba)\n")
		sb.WriteString("    · rcases Nat.le_total _d _a with _hda | _had\n")
		sb.WriteString("      · exact _hsw23 _a _b _c _d (_hsw12 _a _b _d _c (_hsort _a _d _b _c _hcb _hbd _hda))\n")
		sb.WriteString("      · exact _hsw23 _a _b _c _d (_hsw12 _a _b _d _c (_hsw01 _a _d _b _c (_hsort _d _a _b _c _hcb _hba _had)))\n")
		sb.WriteString("have _hins3 : ∀ _a _b _c _d : Nat, _b ≤ _a → _P _a _b _c _d := by\n")
		sb.WriteString("  intro _a _b _c _d _hba\n")
		sb.WriteString("  rcases Nat.le_total _c _b with _hcb | _hbc\n")
		sb.WriteString("  · exact _hins4 _a _b _c _d _hcb _hba\n")
		sb.WriteString("  · rcases Nat.le_total _c _a with _hca | _hac\n")
		sb.WriteString("    · exact _hsw12 _a _b _c _d (_hins4 _a _c _b _d _hbc _hca)\n")
		sb.WriteString("    · exact _hsw12 _a _b _c _d (_hsw01 _a _c _b _d (_hins4 _c _a _b _d _hba _hac))\n")
		fmt.Fprintf(&sb, "intro %s %s %s %s\n", a, b, c, d)
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", b, a, hba, hab)
		fmt.Fprintf(&sb, "· exact _hins3 %s %s %s %s %s\n", a, b, c, d, hba)
		fmt.Fprintf(&sb, "· exact _hsw01 %s %s %s %s (_hins3 %s %s %s %s %s)", a, b, c, d, b, a, c, d, hab)
		return sb.String(), true
	}

	if len(order) == 5 {
		gapVars := []string{"_g0", "_u0", "_v0", "_w0", "_z0"}
		g0 := newRatPoly(gapVars)
		g0.setExp([]int{1, 0, 0, 0, 0}, big.NewRat(1, 1))
		u0 := newRatPoly(gapVars)
		u0.setExp([]int{0, 1, 0, 0, 0}, big.NewRat(1, 1))
		v0 := newRatPoly(gapVars)
		v0.setExp([]int{0, 0, 1, 0, 0}, big.NewRat(1, 1))
		w0 := newRatPoly(gapVars)
		w0.setExp([]int{0, 0, 0, 1, 0}, big.NewRat(1, 1))
		z0 := newRatPoly(gapVars)
		z0.setExp([]int{0, 0, 0, 0, 1}, big.NewRat(1, 1))
		// Substitute order[0] = e+u+v+w+z, order[1] = e+u+v+w, order[2] = e+u+v, order[3] = e+u, order[4] = e.
		dP := g0.add(u0)
		cP := dP.add(v0)
		bP := cP.add(w0)
		aP := bP.add(z0)
		gapDiff := substituteRatPoly(diff, gapVars, []*ratPoly{aP, bP, cP, dP, g0})
		if !isIntPolyAllNonneg(gapDiff) {
			return "", false
		}

		pVars := []string{"_x0", "_x1", "_x2", "_x3", "_x4"}
		pMap := map[string]string{
			order[0]: "_x0",
			order[1]: "_x1",
			order[2]: "_x2",
			order[3]: "_x3",
			order[4]: "_x4",
		}
		loP := renderQuotArith(loNode, pMap, false)
		hiP := renderQuotArith(hiNode, pMap, false)

		gapMap := map[string]string{
			order[0]: "(_g0 + _u0 + _v0 + _w0 + _z0)",
			order[1]: "(_g0 + _u0 + _v0 + _w0)",
			order[2]: "(_g0 + _u0 + _v0)",
			order[3]: "(_g0 + _u0)",
			order[4]: "_g0",
		}
		loGap := renderQuotArith(loNode, gapMap, false)
		hiGap := renderQuotArith(hiNode, gapMap, false)

		a, b, c, d, e := order[0], order[1], order[2], order[3], order[4]
		used := map[string]bool{a: true, b: true, c: true, d: true, e: true}
		predName := freshLocalName("_P", used)
		hordName := freshLocalName("_hord", used)
		hsw01 := freshLocalName("_hsw01", used)
		hrot5 := freshLocalName("_hrot5", used)
		hsw12 := freshLocalName("_hsw12", used)
		hsw23 := freshLocalName("_hsw23", used)
		hsw34 := freshLocalName("_hsw34", used)
		hsort := freshLocalName("_hsort", used)
		hins5 := freshLocalName("_hins5", used)
		hins4 := freshLocalName("_hins4", used)
		hins3 := freshLocalName("_hins3", used)
		hba := freshLocalName("_hba", used)
		hab := freshLocalName("_hab", used)

		// Dispatch all 120 S_5 permutations via a linear-depth 5-element insertion
		// sorting network built from just 2 S_5 generators (`_hsw01` and `_hrot5`).
		var sb strings.Builder
		fmt.Fprintf(&sb, "let %s : Nat → Nat → Nat → Nat → Nat → Prop := fun _x0 _x1 _x2 _x3 _x4 => %s ≤ %s\n", predName, loP, hiP)
		fmt.Fprintf(&sb, "have %s : ∀ _g0 _u0 _v0 _w0 _z0 : Nat, %s (_g0 + _u0 + _v0 + _w0 + _z0) (_g0 + _u0 + _v0 + _w0) (_g0 + _u0 + _v0) (_g0 + _u0) _g0 := by\n", hordName, predName)
		sb.WriteString("  intro _g0 _u0 _v0 _w0 _z0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapDiff, loGap, hiGap, "  "))
		sb.WriteByte('\n')
		sb.WriteString(emitNatPermInvariantLemma(hsw01, predName, pVars, []string{"_x1", "_x0", "_x2", "_x3", "_x4"}, loNode, hiNode, order, ""))
		sb.WriteString(emitNatPermInvariantLemma(hrot5, predName, pVars, []string{"_x1", "_x2", "_x3", "_x4", "_x0"}, loNode, hiNode, order, ""))
		fmt.Fprintf(&sb, "have %s : ∀ _x0 _x1 _x2 _x3 _x4 : Nat, %s _x0 _x2 _x1 _x3 _x4 → %s _x0 _x1 _x2 _x3 _x4 :=\n", hsw12, predName, predName)
		fmt.Fprintf(&sb, "  fun _x0 _x1 _x2 _x3 _x4 _hs => %s _x0 _x1 _x2 _x3 _x4 (%s _x1 _x2 _x3 _x4 _x0 (%s _x2 _x1 _x3 _x4 _x0 (%s _x1 _x3 _x4 _x0 _x2 (%s _x3 _x4 _x0 _x2 _x1 (%s _x4 _x0 _x2 _x1 _x3 _hs)))))\n", hrot5, hsw01, hrot5, hrot5, hrot5, hrot5)
		fmt.Fprintf(&sb, "have %s : ∀ _x0 _x1 _x2 _x3 _x4 : Nat, %s _x0 _x1 _x3 _x2 _x4 → %s _x0 _x1 _x2 _x3 _x4 :=\n", hsw23, predName, predName)
		fmt.Fprintf(&sb, "  fun _x0 _x1 _x2 _x3 _x4 _hs => %s _x0 _x1 _x2 _x3 _x4 (%s _x1 _x2 _x3 _x4 _x0 (%s _x2 _x3 _x4 _x0 _x1 (%s _x3 _x2 _x4 _x0 _x1 (%s _x2 _x4 _x0 _x1 _x3 (%s _x4 _x0 _x1 _x3 _x2 _hs)))))\n", hrot5, hrot5, hsw01, hrot5, hrot5, hrot5)
		fmt.Fprintf(&sb, "have %s : ∀ _x0 _x1 _x2 _x3 _x4 : Nat, %s _x0 _x1 _x2 _x4 _x3 → %s _x0 _x1 _x2 _x3 _x4 :=\n", hsw34, predName, predName)
		fmt.Fprintf(&sb, "  fun _x0 _x1 _x2 _x3 _x4 _hs => %s _x0 _x1 _x2 _x3 _x4 (%s _x1 _x2 _x3 _x4 _x0 (%s _x2 _x3 _x4 _x0 _x1 (%s _x3 _x4 _x0 _x1 _x2 (%s _x4 _x3 _x0 _x1 _x2 (%s _x3 _x0 _x1 _x2 _x4 _hs)))))\n", hrot5, hrot5, hrot5, hsw01, hrot5, hrot5)
		fmt.Fprintf(&sb, "have %s : ∀ _a _b _c _d _e : Nat, _e ≤ _d → _d ≤ _c → _c ≤ _b → _b ≤ _a → %s _a _b _c _d _e := by\n", hsort, predName)
		sb.WriteString("  intro _a _b _c _d _e _hed _hdc _hcb _hba\n")
		sb.WriteString("  obtain ⟨_u, rfl⟩ := Nat.exists_eq_add_of_le _hed\n")
		sb.WriteString("  obtain ⟨_v, rfl⟩ := Nat.exists_eq_add_of_le _hdc\n")
		sb.WriteString("  obtain ⟨_w, rfl⟩ := Nat.exists_eq_add_of_le _hcb\n")
		sb.WriteString("  obtain ⟨_z, rfl⟩ := Nat.exists_eq_add_of_le _hba\n")
		fmt.Fprintf(&sb, "  exact %s _e _u _v _w _z\n", hordName)
		fmt.Fprintf(&sb, "have %s : ∀ _a _b _c _d _e : Nat, _d ≤ _c → _c ≤ _b → _b ≤ _a → %s _a _b _c _d _e := by\n", hins5, predName)
		sb.WriteString("  intro _a _b _c _d _e _hdc _hcb _hba\n")
		sb.WriteString("  rcases Nat.le_total _e _d with _hed | _hde\n")
		fmt.Fprintf(&sb, "  · exact %s _a _b _c _d _e _hed _hdc _hcb _hba\n", hsort)
		sb.WriteString("  · rcases Nat.le_total _e _c with _hec | _hce\n")
		fmt.Fprintf(&sb, "    · exact %s _a _b _c _d _e (%s _a _b _c _e _d _hde _hec _hcb _hba)\n", hsw34, hsort)
		sb.WriteString("    · rcases Nat.le_total _e _b with _heb | _hbe\n")
		fmt.Fprintf(&sb, "      · exact %s _a _b _c _d _e (%s _a _b _c _e _d (%s _a _b _e _c _d _hdc _hce _heb _hba))\n", hsw34, hsw23, hsort)
		sb.WriteString("      · rcases Nat.le_total _e _a with _hea | _hae\n")
		fmt.Fprintf(&sb, "        · exact %s _a _b _c _d _e (%s _a _b _c _e _d (%s _a _b _e _c _d (%s _a _e _b _c _d _hdc _hcb _hbe _hea)))\n", hsw34, hsw23, hsw12, hsort)
		fmt.Fprintf(&sb, "        · exact %s _a _b _c _d _e (%s _a _b _c _e _d (%s _a _b _e _c _d (%s _a _e _b _c _d (%s _e _a _b _c _d _hdc _hcb _hba _hae))))\n", hsw34, hsw23, hsw12, hsw01, hsort)
		fmt.Fprintf(&sb, "have %s : ∀ _a _b _c _d _e : Nat, _c ≤ _b → _b ≤ _a → %s _a _b _c _d _e := by\n", hins4, predName)
		sb.WriteString("  intro _a _b _c _d _e _hcb _hba\n")
		sb.WriteString("  rcases Nat.le_total _d _c with _hdc | _hcd\n")
		fmt.Fprintf(&sb, "  · exact %s _a _b _c _d _e _hdc _hcb _hba\n", hins5)
		sb.WriteString("  · rcases Nat.le_total _d _b with _hdb | _hbd\n")
		fmt.Fprintf(&sb, "    · exact %s _a _b _c _d _e (%s _a _b _d _c _e _hcd _hdb _hba)\n", hsw23, hins5)
		sb.WriteString("    · rcases Nat.le_total _d _a with _hda | _had\n")
		fmt.Fprintf(&sb, "      · exact %s _a _b _c _d _e (%s _a _b _d _c _e (%s _a _d _b _c _e _hcb _hbd _hda))\n", hsw23, hsw12, hins5)
		fmt.Fprintf(&sb, "      · exact %s _a _b _c _d _e (%s _a _b _d _c _e (%s _a _d _b _c _e (%s _d _a _b _c _e _hcb _hba _had)))\n", hsw23, hsw12, hsw01, hins5)
		fmt.Fprintf(&sb, "have %s : ∀ _a _b _c _d _e : Nat, _b ≤ _a → %s _a _b _c _d _e := by\n", hins3, predName)
		sb.WriteString("  intro _a _b _c _d _e _hba\n")
		sb.WriteString("  rcases Nat.le_total _c _b with _hcb | _hbc\n")
		fmt.Fprintf(&sb, "  · exact %s _a _b _c _d _e _hcb _hba\n", hins4)
		sb.WriteString("  · rcases Nat.le_total _c _a with _hca | _hac\n")
		fmt.Fprintf(&sb, "    · exact %s _a _b _c _d _e (%s _a _c _b _d _e _hbc _hca)\n", hsw12, hins4)
		fmt.Fprintf(&sb, "    · exact %s _a _b _c _d _e (%s _a _c _b _d _e (%s _c _a _b _d _e _hba _hac))\n", hsw12, hsw01, hins4)
		fmt.Fprintf(&sb, "intro %s %s %s %s %s\n", a, b, c, d, e)
		fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", b, a, hba, hab)
		fmt.Fprintf(&sb, "· exact %s %s %s %s %s %s %s\n", hins3, a, b, c, d, e, hba)
		fmt.Fprintf(&sb, "· exact %s %s %s %s %s %s (%s %s %s %s %s %s %s)", hsw01, a, b, c, d, e, hins3, b, a, c, d, e, hab)
		return sb.String(), true
	}

	return "", false
}

// synthNatAsymmetric2GapCone proves asymmetric 2-variable Nat polynomial
// inequalities (such as weighted AM-GM and discrete Young inequalities) when
// BOTH order substitutions `a = b + u` (`b ≤ a`) and `b = a + u` (`a ≤ b`)
// yield polynomials with all nonnegative integer coefficients.
func synthNatAsymmetric2GapCone(order []string, loNode, hiNode arithNode, diff *ratPoly) (string, bool) {
	if len(order) != 2 {
		return "", false
	}

	gapVars := []string{"_g0", "_u0"}
	g0 := newRatPoly(gapVars)
	g0.setExp([]int{1, 0}, big.NewRat(1, 1))
	u0 := newRatPoly(gapVars)
	u0.setExp([]int{0, 1}, big.NewRat(1, 1))

	// Check BOTH order branches:
	//   Branch 1 (order[1] ≤ order[0]): order[0] = _g0 + _u0, order[1] = _g0
	//   Branch 2 (order[0] ≤ order[1]): order[0] = _g0,       order[1] = _g0 + _u0
	gapAB := substituteRatPoly(diff, gapVars, []*ratPoly{g0.add(u0), g0})
	if !isIntPolyAllNonneg(gapAB) {
		return "", false
	}
	gapBA := substituteRatPoly(diff, gapVars, []*ratPoly{g0, g0.add(u0)})
	if !isIntPolyAllNonneg(gapBA) {
		return "", false
	}

	pMap := map[string]string{order[0]: "_x0", order[1]: "_x1"}
	loP := renderQuotArith(loNode, pMap, false)
	hiP := renderQuotArith(hiNode, pMap, false)

	abMap := map[string]string{
		order[0]: "(_g0 + _u0)",
		order[1]: "_g0",
	}
	baMap := map[string]string{
		order[0]: "_g0",
		order[1]: "(_g0 + _u0)",
	}
	loAB := renderQuotArith(loNode, abMap, false)
	hiAB := renderQuotArith(hiNode, abMap, false)
	loBA := renderQuotArith(loNode, baMap, false)
	hiBA := renderQuotArith(hiNode, baMap, false)

	used := map[string]bool{order[0]: true, order[1]: true}
	predName := freshLocalName("_P", used)
	habName := freshLocalName("_hab", used)
	hbaName := freshLocalName("_hba", used)
	hVar := freshLocalName("_h", used)
	uVar := freshLocalName("_u", used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "let %s : Nat → Nat → Prop := fun _x0 _x1 => %s ≤ %s\n", predName, loP, hiP)
	fmt.Fprintf(&sb, "have %s : ∀ _g0 _u0 : Nat, %s (_g0 + _u0) _g0 := by\n", habName, predName)
	sb.WriteString("  intro _g0 _u0\n")
	sb.WriteString(emitNatCastPolyNonnegProof(gapAB, loAB, hiAB, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "have %s : ∀ _g0 _u0 : Nat, %s _g0 (_g0 + _u0) := by\n", hbaName, predName)
	sb.WriteString("  intro _g0 _u0\n")
	sb.WriteString(emitNatCastPolyNonnegProof(gapBA, loBA, hiBA, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "intro %s %s\n", order[0], order[1])
	fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s | %s\n", order[1], order[0], hVar, hVar)
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact %s %s %s\n", uVar, hVar, habName, order[1], uVar)
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact %s %s %s", uVar, hVar, hbaName, order[0], uVar)
	return sb.String(), true
}

// synthNatCyclic3GapCone proves cyclic 3-variable Nat polynomial inequalities by
// anchoring the minimum variable in only 3 cyclic cases (`c ≤ a ∧ c ≤ b`,
// `a ≤ b ∧ a ≤ c`, `b ≤ c ∧ b ≤ a`) via `x = m + u, y = m + v`. If `diff(m, u, v)`
// already has all nonnegative coefficients it closes directly in 3 branches; if
// `(u, v)` has mixed signs it splits `_hmin` into `u = v + w` and `v = u + w`.
func synthNatCyclic3GapCone(order []string, loNode, hiNode arithNode, diff *ratPoly) (string, bool) {
	if len(order) != 3 {
		return "", false
	}

	minVars := []string{"_m0", "_u0", "_v0"}
	m0 := newRatPoly(minVars)
	m0.setExp([]int{1, 0, 0}, big.NewRat(1, 1))
	u0 := newRatPoly(minVars)
	u0.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
	v0 := newRatPoly(minVars)
	v0.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
	minDiff := substituteRatPoly(diff, minVars, []*ratPoly{m0.add(u0), m0.add(v0), m0})

	directOK := isIntPolyAllNonneg(minDiff)
	var gapUV, gapVU *ratPoly
	if !directOK {
		uvVars := []string{"_m0", "_v0", "_w0"}
		mUV := newRatPoly(uvVars)
		mUV.setExp([]int{1, 0, 0}, big.NewRat(1, 1))
		vUV := newRatPoly(uvVars)
		vUV.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
		wUV := newRatPoly(uvVars)
		wUV.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
		gapUV = substituteRatPoly(diff, uvVars, []*ratPoly{mUV.add(vUV).add(wUV), mUV.add(vUV), mUV})
		if !isIntPolyAllNonneg(gapUV) {
			return "", false
		}

		vuVars := []string{"_m0", "_u0", "_w0"}
		mVU := newRatPoly(vuVars)
		mVU.setExp([]int{1, 0, 0}, big.NewRat(1, 1))
		uVU := newRatPoly(vuVars)
		uVU.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
		wVU := newRatPoly(vuVars)
		wVU.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
		gapVU = substituteRatPoly(diff, vuVars, []*ratPoly{mVU.add(uVU), mVU.add(uVU).add(wVU), mVU})
		if !isIntPolyAllNonneg(gapVU) {
			return "", false
		}
	}

	pVars := []string{"_x0", "_x1", "_x2"}
	pMap := map[string]string{order[0]: "_x0", order[1]: "_x1", order[2]: "_x2"}
	loP := renderQuotArith(loNode, pMap, false)
	hiP := renderQuotArith(hiNode, pMap, false)

	a, b, c := order[0], order[1], order[2]
	used := map[string]bool{a: true, b: true, c: true}
	h3 := freshLocalName("_h3", used)
	hca := freshLocalName("_hca", used)
	hcb := freshLocalName("_hcb", used)
	hab := freshLocalName("_hab", used)
	hac := freshLocalName("_hac", used)
	hbc := freshLocalName("_hbc", used)
	hba := freshLocalName("_hba", used)
	uVar := freshLocalName("_u", used)
	vVar := freshLocalName("_v", used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "let _P : Nat → Nat → Nat → Prop := fun _x0 _x1 _x2 => %s ≤ %s\n", loP, hiP)
	if directOK {
		minMap := map[string]string{
			order[0]: "(_m0 + _u0)",
			order[1]: "(_m0 + _v0)",
			order[2]: "_m0",
		}
		loMin := renderQuotArith(loNode, minMap, false)
		hiMin := renderQuotArith(hiNode, minMap, false)
		sb.WriteString("have _hmin : ∀ _m0 _u0 _v0 : Nat, _P (_m0 + _u0) (_m0 + _v0) _m0 := by\n")
		sb.WriteString("  intro _m0 _u0 _v0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(minDiff, loMin, hiMin, "  "))
		sb.WriteByte('\n')
	} else {
		uvMap := map[string]string{
			order[0]: "(_m0 + (_v0 + _w0))",
			order[1]: "(_m0 + _v0)",
			order[2]: "_m0",
		}
		vuMap := map[string]string{
			order[0]: "(_m0 + _u0)",
			order[1]: "(_m0 + (_u0 + _w0))",
			order[2]: "_m0",
		}
		loUV := renderQuotArith(loNode, uvMap, false)
		hiUV := renderQuotArith(hiNode, uvMap, false)
		loVU := renderQuotArith(loNode, vuMap, false)
		hiVU := renderQuotArith(hiNode, vuMap, false)

		sb.WriteString("have _huv : ∀ _m0 _v0 _w0 : Nat, _P (_m0 + (_v0 + _w0)) (_m0 + _v0) _m0 := by\n")
		sb.WriteString("  intro _m0 _v0 _w0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapUV, loUV, hiUV, "  "))
		sb.WriteByte('\n')
		sb.WriteString("have _hvu : ∀ _m0 _u0 _w0 : Nat, _P (_m0 + _u0) (_m0 + (_u0 + _w0)) _m0 := by\n")
		sb.WriteString("  intro _m0 _u0 _w0\n")
		sb.WriteString(emitNatCastPolyNonnegProof(gapVU, loVU, hiVU, "  "))
		sb.WriteByte('\n')
		sb.WriteString("have _hmin : ∀ _m0 _u0 _v0 : Nat, _P (_m0 + _u0) (_m0 + _v0) _m0 := by\n")
		sb.WriteString("  intro _m0 _u0 _v0\n")
		sb.WriteString("  rcases Nat.le_total _v0 _u0 with _h | _h\n")
		sb.WriteString("  · obtain ⟨_w0, rfl⟩ := Nat.exists_eq_add_of_le _h\n")
		sb.WriteString("    exact _huv _m0 _v0 _w0\n")
		sb.WriteString("  · obtain ⟨_w0, rfl⟩ := Nat.exists_eq_add_of_le _h\n")
		sb.WriteString("    exact _hvu _m0 _u0 _w0\n")
	}

	sb.WriteString(emitNatPermInvariantLemma("_hrot", "_P", pVars, []string{"_x1", "_x2", "_x0"}, loNode, hiNode, order, ""))
	fmt.Fprintf(&sb, "intro %s %s %s\n", a, b, c)
	fmt.Fprintf(&sb, "have %s : (%s ≤ %s ∧ %s ≤ %s) ∨ (%s ≤ %s ∧ %s ≤ %s) ∨ (%s ≤ %s ∧ %s ≤ %s) := by omega\n",
		h3, c, a, c, b, a, b, a, c, b, c, b, a)
	fmt.Fprintf(&sb, "rcases %s with ⟨%s, %s⟩ | ⟨%s, %s⟩ | ⟨%s, %s⟩\n", h3, hca, hcb, hab, hac, hbc, hba)
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact _hmin %s %s %s\n", uVar, hca, vVar, hcb, c, uVar, vVar)
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact _hrot _ _ _ (_hmin %s %s %s)\n", uVar, hab, vVar, hac, a, uVar, vVar)
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n  exact _hrot _ _ _ (_hrot _ _ _ (_hmin %s %s %s))", uVar, hbc, vVar, hba, b, uVar, vVar)
	return sb.String(), true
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
	if len(terms) == 0 || len(terms) > 16 {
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

func verifyClearedSOSIdentity(diff *ratPoly, scale *big.Int, cleared []intSOSTerm) bool {
	if scale == nil || scale.Sign() <= 0 || len(cleared) == 0 {
		return false
	}
	lhs := diff.mul(newRatPolyConst(diff.vars, new(big.Rat).SetInt(scale)))
	rhs := newRatPoly(diff.vars)
	for _, ct := range cleared {
		if ct.weight == nil || ct.weight.Sign() <= 0 || ct.poly == nil {
			return false
		}
		sq := ct.poly.mul(ct.poly)
		scaledSq := sq.mul(newRatPolyConst(diff.vars, new(big.Rat).SetInt(ct.weight)))
		rhs = rhs.add(scaledSq)
	}
	return len(lhs.sub(rhs).terms) == 0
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

// synthSparseComponentSOS partitions the Newton-diagonal monomial basis of diff
// into independent connected components induced by diff's nonzero terms and solves
// each compact block via exact rational Cholesky/Gram SOS. For example, 3D
// Cauchy-Schwarz decomposes into three 2x2 blocks and 4D Cauchy-Schwarz into
// six 2x2 blocks.
func synthSparseComponentSOS(diff *ratPoly, sparseBasis [][]int) ([]kernel.SOSTerm, bool) {
	m := len(sparseBasis)
	if m == 0 || m > 20 {
		return nil, false
	}

	pairMap := make(map[string][]gramPair, m*(m+1)/2)
	for i := 0; i < m; i++ {
		for j := i; j < m; j++ {
			k := monoKey(addExps(sparseBasis[i], sparseBasis[j]))
			pairMap[k] = append(pairMap[k], gramPair{i: i, j: j})
		}
	}

	parent := make([]int, m)
	for i := range parent {
		parent[i] = i
	}
	var find func(int) int
	find = func(x int) int {
		for parent[x] != x {
			parent[x] = parent[parent[x]]
			x = parent[x]
		}
		return x
	}
	union := func(a, b int) {
		ra, rb := find(a), find(b)
		if ra != rb {
			if ra < rb {
				parent[rb] = ra
			} else {
				parent[ra] = rb
			}
		}
	}

	diffKeys := sortedMonoKeys(diff)
	for _, k := range diffKeys {
		pairs := pairMap[k]
		if len(pairs) == 0 {
			return nil, false
		}
		anchor := pairs[0].i
		for _, pr := range pairs {
			union(anchor, pr.i)
			union(anchor, pr.j)
		}
	}

	compMembers := make(map[int][]int)
	var roots []int
	for i := 0; i < m; i++ {
		r := find(i)
		if _, exists := compMembers[r]; !exists {
			roots = append(roots, r)
		}
		compMembers[r] = append(compMembers[r], i)
	}
	sort.Ints(roots)

	maxComp := 10
	if len(diff.vars) <= 4 {
		maxComp = 12
	}
	compDiffs := make(map[int]*ratPoly, len(roots))
	for _, r := range roots {
		if len(compMembers[r]) > maxComp {
			return nil, false
		}
		compDiffs[r] = newRatPoly(diff.vars)
	}
	for _, k := range diffKeys {
		r := find(pairMap[k][0].i)
		compDiffs[r].terms[k] = new(big.Rat).Set(diff.terms[k])
	}

	var allTerms []kernel.SOSTerm
	for _, r := range roots {
		cd := compDiffs[r]
		if len(cd.terms) == 0 {
			continue
		}
		members := compMembers[r]
		compBasis := make([][]int, len(members))
		for idx, bi := range members {
			compBasis[idx] = sparseBasis[bi]
		}
		constraints := buildGramConstraints(compBasis)
		freePairs := collectFreePairs(constraints)
		terms, ok := trySynthesizeForBound(cd, big.NewRat(0, 1), compBasis, constraints, freePairs)
		if !ok || len(terms) == 0 {
			return nil, false
		}
		allTerms = append(allTerms, terms...)
	}
	if len(allTerms) == 0 {
		return nil, false
	}
	return allTerms, true
}

func synthSOSLeanProof(order []string, loNode, hiNode arithNode, diff *ratPoly, isInt bool) (string, bool) {
	var sosTerms []kernel.SOSTerm

	// Fast Newton-polytope diagonal-support basis: first partition into connected
	// components (solves 2D/3D/4D Cauchy-Schwarz & high-dim sparse quadratics in <0.1ms),
	// then fall back to single-block sparse Gram when compact.
	maxSparse := 10
	if len(order) <= 4 {
		maxSparse = 12
	}
	sparseBasis := newtonDiagonalBasis(diff)
	if terms, ok := synthSparseComponentSOS(diff, sparseBasis); ok && len(terms) > 0 {
		sosTerms = terms
	} else if len(sparseBasis) > 0 && len(sparseBasis) <= maxSparse {
		constraints := buildGramConstraints(sparseBasis)
		freePairs := collectFreePairs(constraints)
		if terms, ok := trySynthesizeForBound(diff, big.NewRat(0, 1), sparseBasis, constraints, freePairs); ok && len(terms) > 0 {
			sosTerms = terms
		}
	}
	if len(sosTerms) == 0 && len(order) <= 4 {
		res := SynthesizeSOS(diff.format(), "0", order)
		if !res.found || len(res.terms) == 0 {
			return "", false
		}
		sosTerms = res.terms
	}
	if len(sosTerms) == 0 {
		return "", false
	}
	scale, cleared, ok := clearSOSTermDenominators(sosTerms, order)
	if !ok || !verifyClearedSOSIdentity(diff, scale, cleared) {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	castMap := make(map[string]string, len(order))
	used := make(map[string]bool, len(order)+len(cleared)+4)
	for _, v := range order {
		idMap[v] = v
		used[v] = true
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

	hidName := freshLocalName("_hid", used)
	hsqName := freshLocalName("_hsq", used)
	hcastName := freshLocalName("_hcast", used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	fmt.Fprintf(&sb, "have %s : %s = %s := by grind only\n", hidName, lhsScaled, strings.Join(sumParts, " + "))
	fmt.Fprintf(&sb, "have %s : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n", hsqName)
	sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
	sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
	for i, qExpr := range qExprs {
		sName := freshLocalName(fmt.Sprintf("_s%d", i), used)
		fmt.Fprintf(&sb, "have %s := %s (%s)\n", sName, hsqName, qExpr)
	}
	if isInt {
		sb.WriteString("omega")
	} else {
		fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hcastName, loInt, hiInt)
		fmt.Fprintf(&sb, "exact Int.ofNat_le.mp %s", hcastName)
	}
	return sb.String(), true
}

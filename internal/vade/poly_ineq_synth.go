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
	if body, ok := synthCauchySchwarzDegreeSum(stmt); ok {
		return body, true
	}
	if body, ok := synthPolyWithLetExpansion(stmt); ok {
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

// ============================================================================
// General Hypothesis Peeling, Int->Nat Cone Lifting & Equality/Ineq Chaining
// ============================================================================

type peeledCmpHyp struct {
	hypName string
	cmp     cmpProp
}

// peelAllCmpHyps peels all leading implications `H_0 → ... → H_{m-1} → conc`
// (flattening nested conjunctions via `rcases`) and returns the flattened
// comparison hypotheses plus the conclusion comparison. If any non-comparison
// hypothesis (e.g. disjunction) is encountered, allCmp is false, though
// topHypNames and conc are still returned when conc is a cmpProp so global SOS
// can still run safely.
func peelAllCmpHyps(body propNode, used map[string]bool) (topHypNames []string, rcasesLines []string, hyps []peeledCmpHyp, conc cmpProp, allCmp bool, ok bool) {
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
		return nil, nil, nil, cmpProp{}, false, false
	}
	if len(rawHyps) == 0 {
		return nil, nil, nil, c, true, true
	}

	allCmp = true
	for i, h := range rawHyps {
		hName := freshLocalName(fmt.Sprintf("_h%d", i), used)
		topHypNames = append(topHypNames, hName)
		if _, isAnd := h.(binProp); isAnd && h.(binProp).op == tokAnd {
			var leaves []propNode
			var collect func(node propNode)
			collect = func(node propNode) {
				if bp, okB := node.(binProp); okB && bp.op == tokAnd {
					collect(bp.left)
					collect(bp.right)
					return
				}
				leaves = append(leaves, node)
			}
			collect(h)
			leafNames := make([]string, len(leaves))
			for li, lf := range leaves {
				ln := freshLocalName(fmt.Sprintf("%s_%d", hName, li), used)
				leafNames[li] = ln
				if hCmp, isHCmp := lf.(cmpProp); isHCmp {
					hyps = append(hyps, peeledCmpHyp{hypName: ln, cmp: hCmp})
				} else {
					allCmp = false
				}
			}
			if len(leafNames) > 2 {
				rcasesLines = append(rcasesLines, fmt.Sprintf("try simp only [and_assoc] at %s", hName))
			}
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s⟩", hName, strings.Join(leafNames, ", ")))
		} else if hCmp, isHCmp := h.(cmpProp); isHCmp {
			hyps = append(hyps, peeledCmpHyp{hypName: hName, cmp: hCmp})
		} else {
			allCmp = false
		}
	}
	return topHypNames, rcasesLines, hyps, c, allCmp, true
}

func normalizeCmpToLe(cmp cmpProp, signed bool) (loNode, hiNode arithNode, ok bool) {
	switch cmp.op {
	case tokLe:
		return cmp.left, cmp.right, true
	case tokGe:
		return cmp.right, cmp.left, true
	case tokLt:
		return binArith{op: tokPlus, left: cmp.left, right: intLit{val: big.NewInt(1)}, signed: signed}, cmp.right, true
	case tokGt:
		return binArith{op: tokPlus, left: cmp.right, right: intLit{val: big.NewInt(1)}, signed: signed}, cmp.left, true
	default:
		return nil, nil, false
	}
}

// ratPolyToNatArithNode converts a polynomial with all nonnegative integer
// coefficients into a pure Nat arithNode (no subtraction).
func ratPolyToNatArithNode(p *ratPoly) arithNode {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return intLit{val: big.NewInt(0)}
	}
	nv := len(p.vars)
	var acc arithNode
	for _, k := range keys {
		c := p.terms[k]
		if c == nil || c.Sign() <= 0 || !c.IsInt() {
			continue
		}
		coeff := new(big.Int).Set(c.Num())
		exps := parseMonoKey(k, nv)

		var mono arithNode
		for i, e := range exps {
			if e <= 0 {
				continue
			}
			var fac arithNode
			if e == 1 {
				fac = varRef{name: p.vars[i]}
			} else {
				fac = binArith{op: tokCaret, left: varRef{name: p.vars[i]}, right: intLit{val: big.NewInt(int64(e))}, signed: false}
			}
			if mono == nil {
				mono = fac
			} else {
				mono = binArith{op: tokStar, left: mono, right: fac, signed: false}
			}
		}

		var term arithNode
		if mono == nil {
			term = intLit{val: coeff}
		} else if coeff.Cmp(big.NewInt(1)) == 0 {
			term = mono
		} else {
			term = binArith{op: tokStar, left: intLit{val: coeff}, right: mono, signed: false}
		}

		if acc == nil {
			acc = term
		} else {
			acc = binArith{op: tokPlus, left: acc, right: term, signed: false}
		}
	}
	if acc == nil {
		return intLit{val: big.NewInt(0)}
	}
	return acc
}

// splitIntRatPoly splits an integer-coefficient ratPoly into pPos - pNeg where
// both pPos and pNeg have exclusively positive integer coefficients.
func splitIntRatPoly(p *ratPoly) (pPos, pNeg *ratPoly, ok bool) {
	pPos = newRatPoly(p.vars)
	pNeg = newRatPoly(p.vars)
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if !c.IsInt() {
			return nil, nil, false
		}
		if c.Sign() > 0 {
			pPos.terms[k] = new(big.Rat).Set(c)
		} else {
			pNeg.terms[k] = new(big.Rat).Neg(c)
		}
	}
	return pPos, pNeg, true
}

func ratPolyUsedVars(p *ratPoly) []string {
	nv := len(p.vars)
	used := make([]bool, nv)
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		for i, e := range exps {
			if e > 0 {
				used[i] = true
			}
		}
	}
	var out []string
	for i, v := range p.vars {
		if used[i] {
			out = append(out, v)
		}
	}
	return out
}

// restrictRatPoly re-indexes p onto subVars (all nonzero terms of p must only
// mention variables in subVars).
func restrictRatPoly(p *ratPoly, subVars []string) (*ratPoly, bool) {
	subIdx := make(map[string]int, len(subVars))
	for i, v := range subVars {
		subIdx[v] = i
	}
	nv := len(p.vars)
	out := newRatPoly(subVars)
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		ne := make([]int, len(subVars))
		for i, e := range exps {
			if e == 0 {
				continue
			}
			j, ok := subIdx[p.vars[i]]
			if !ok {
				return nil, false
			}
			ne[j] = e
		}
		out.setExp(ne, c)
	}
	return out, true
}

// extractIntVarConstLowerBounds extracts the strongest constant lower bound
// `v ≥ c` implied by the peeled Int comparison hypotheses (including transitive
// propagation through variable inequalities `u ≤ v` / `u < v`).
func extractIntVarConstLowerBounds(order []string, hyps []peeledCmpHyp) (map[string]*big.Int, [][3]string) {
	orderSet := make(map[string]bool, len(order))
	for _, v := range order {
		orderSet[v] = true
	}
	bounds := make(map[string]*big.Int)
	setBound := func(v string, val *big.Int) {
		if cur, ok := bounds[v]; !ok || val.Cmp(cur) > 0 {
			bounds[v] = new(big.Int).Set(val)
		}
	}

	type varEdge struct {
		lo, hi string
		delta  int64
	}
	var edges []varEdge
	var orderPairs [][3]string // (loVar, hiVar, "0" or "1")

	for _, h := range hyps {
		lo, hi, ok := normalizeCmpToLe(h.cmp, true)
		if !ok {
			continue
		}
		// Pattern 1: const ≤ v
		if vr, okV := hi.(varRef); okV && orderSet[vr.name] && !arithNodeHasAnyVar(lo) {
			if val, err := lo.eval(map[string]*big.Int{}); err == nil {
				setBound(vr.name, val)
				continue
			}
		}
		// Pattern 2: const ≤ v - k or v ≥ const via polynomial linear form `a * v + b ≥ 0` with `a > 0`.
		pLo, okL := arithToRatPoly(lo, order)
		pHi, okR := arithToRatPoly(hi, order)
		if okL && okR {
			d := pHi.sub(pLo) // d >= 0
			uv := ratPolyUsedVars(d)
			if len(uv) == 1 && d.totalDegree() == 1 {
				vName := uv[0]
				vIdx := -1
				for i, o := range order {
					if o == vName {
						vIdx = i
						break
					}
				}
				if vIdx >= 0 {
					eV := make([]int, len(order))
					eV[vIdx] = 1
					cV := d.terms[monoKey(eV)]
					c0 := d.terms[monoKey(make([]int, len(order)))]
					if cV != nil && cV.IsInt() && cV.Sign() > 0 && (c0 == nil || c0.IsInt()) {
						// cV * v + c0 >= 0 => v >= ceil(-c0 / cV).
						num := big.NewInt(0)
						if c0 != nil {
							num.Neg(c0.Num())
						}
						den := cV.Num()
						q, r := new(big.Int).QuoRem(num, den, new(big.Int))
						if r.Sign() > 0 {
							q.Add(q, big.NewInt(1))
						}
						setBound(vName, q)
						continue
					}
				}
			}
			// Pattern 3: variable ordering `u + delta ≤ v` (i.e. `v - u - delta >= 0`).
			if len(uv) == 2 && d.totalDegree() == 1 {
				idx0, idx1 := -1, -1
				for i, o := range order {
					if o == uv[0] {
						idx0 = i
					} else if o == uv[1] {
						idx1 = i
					}
				}
				e0 := make([]int, len(order))
				e0[idx0] = 1
				e1 := make([]int, len(order))
				e1[idx1] = 1
				c0 := d.terms[monoKey(e0)]
				c1 := d.terms[monoKey(e1)]
				cc := d.terms[monoKey(make([]int, len(order)))]
				if c0 != nil && c1 != nil && c0.IsInt() && c1.IsInt() && (cc == nil || cc.IsInt()) {
					var constVal int64
					if cc != nil && cc.Num().IsInt64() {
						constVal = cc.Num().Int64()
					}
					if c0.Cmp(big.NewRat(1, 1)) == 0 && c1.Cmp(big.NewRat(-1, 1)) == 0 && constVal <= 0 {
						// uv[0] - uv[1] - (-constVal) >= 0 => uv[1] + (-constVal) <= uv[0]
						edges = append(edges, varEdge{lo: uv[1], hi: uv[0], delta: -constVal})
						orderPairs = append(orderPairs, [3]string{uv[1], uv[0], fmt.Sprintf("%d", -constVal)})
					} else if c1.Cmp(big.NewRat(1, 1)) == 0 && c0.Cmp(big.NewRat(-1, 1)) == 0 && constVal <= 0 {
						edges = append(edges, varEdge{lo: uv[0], hi: uv[1], delta: -constVal})
						orderPairs = append(orderPairs, [3]string{uv[0], uv[1], fmt.Sprintf("%d", -constVal)})
					}
				}
			}
		}
	}

	// Propagate lower bounds across variable ordering edges (Bellman-Ford relaxation).
	for round := 0; round < len(order); round++ {
		changed := false
		for _, ed := range edges {
			if bLo, ok := bounds[ed.lo]; ok {
				cand := new(big.Int).Add(bLo, big.NewInt(ed.delta))
				if cur, okHi := bounds[ed.hi]; !okHi || cand.Cmp(cur) > 0 {
					bounds[ed.hi] = cand
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return bounds, orderPairs
}

// synthIntLiftToNat proves a guarded signed Int polynomial inequality
// `H_0 → ... → lo ≤ hi` by lifting every lower-bounded variable `v_i ≥ c_i`
// into `Nat` via `Int.eq_ofNat_of_zero_le`, splitting `diffNat = P_pos - P_neg`
// with zero Nat subtraction, and dispatching to the existing Nat Direct-Cone,
// Symmetric Gap-Cone (S_2..S_5), Asymmetric 2-Var Cone, Cyclic 3-Var Cone, and
// Gram-SOS engines.
func synthIntLiftToNat(order []string, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, baseUsed map[string]bool) (string, bool) {
	if len(topHypNames) == 0 {
		return "", false
	}
	activeVars := ratPolyUsedVars(diff)
	if len(activeVars) == 0 || len(activeVars) > 8 {
		return "", false
	}

	constBounds, _ := extractIntVarConstLowerBounds(order, hyps)
	allNonneg := true
	anyNonZero := false
	for _, v := range activeVars {
		b, ok := constBounds[v]
		if !ok {
			return "", false
		}
		if b.Sign() < 0 {
			allNonneg = false
		}
		if b.Sign() != 0 {
			anyNonZero = true
		}
	}

	type shiftPlan struct {
		shifts map[string]*big.Int
	}
	var plans []shiftPlan
	// Plan A: unshifted c_i = 0 whenever every active variable satisfies v_i >= 0.
	// Preserves homogeneity & symmetry (e.g. Nesbitt with a > 0, Schur with x >= 0).
	if allNonneg {
		z := make(map[string]*big.Int, len(activeVars))
		for _, v := range activeVars {
			z[v] = big.NewInt(0)
		}
		plans = append(plans, shiftPlan{shifts: z})
	}
	// Plan B: exact threshold shift v_i = n_i + c_i (handles strict thresholds like k >= 1 or negative lower bounds).
	if !allNonneg || anyNonZero {
		s := make(map[string]*big.Int, len(activeVars))
		for _, v := range activeVars {
			s[v] = new(big.Int).Set(constBounds[v])
		}
		plans = append(plans, shiftPlan{shifts: s})
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	loIntStr := renderQuotArith(loNode, idMap, true)
	hiIntStr := renderQuotArith(hiNode, idMap, true)

	for _, plan := range plans {
		used := make(map[string]bool, len(baseUsed)+3*len(activeVars)+8)
		for k, v := range baseUsed {
			used[k] = v
		}
		natVars := make([]string, len(activeVars))
		heqNames := make([]string, len(activeVars))
		for i := range activeVars {
			natVars[i] = freshLocalName(fmt.Sprintf("_n%d", i), used)
			heqNames[i] = freshLocalName(fmt.Sprintf("_heq%d", i), used)
		}

		// Substitute activeVars[i] = natVars[i] + shift_i (and 0 for unused binder vars).
		activeIdx := make(map[string]int, len(activeVars))
		for i, v := range activeVars {
			activeIdx[v] = i
		}
		subs := make([]*ratPoly, len(order))
		for i, v := range order {
			if ai, ok := activeIdx[v]; ok {
				sp := newRatPoly(natVars)
				e := make([]int, len(natVars))
				e[ai] = 1
				sp.setExp(e, big.NewRat(1, 1))
				if sh := plan.shifts[v]; sh.Sign() != 0 {
					sp.addExp(make([]int, len(natVars)), new(big.Rat).SetInt(sh))
				}
				subs[i] = sp
			} else {
				subs[i] = newRatPoly(natVars)
			}
		}

		diffNat := substituteRatPoly(diff, natVars, subs)
		natIdMap := make(map[string]string, len(natVars))
		for _, nv := range natVars {
			natIdMap[nv] = nv
		}

		emitObtainLines := func(sb *strings.Builder) {
			for i, v := range activeVars {
				sh := plan.shifts[v]
				var shiftedExpr string
				if sh.Sign() == 0 {
					shiftedExpr = v
				} else if sh.Sign() > 0 {
					shiftedExpr = fmt.Sprintf("%s - %s", v, sh.String())
				} else {
					absSh := new(big.Int).Neg(sh)
					shiftedExpr = fmt.Sprintf("%s + %s", v, absSh.String())
				}
				fmt.Fprintf(sb, "obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s by omega)\n",
					natVars[i], heqNames[i], shiftedExpr)
			}
		}

		// Fast path: diffNat has all nonnegative integer coefficients directly!
		if isIntPolyAllNonneg(diffNat) {
			posNode := ratPolyToNatArithNode(diffNat)
			posStr := renderQuotArith(posNode, natIdMap, false)
			hnn := freshLocalName("_hnn", used)
			hid := freshLocalName("_hid", used)

			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}
			emitObtainLines(&sb)
			if len(diffNat.terms) == 0 {
				fmt.Fprintf(&sb, "have %s : (%s) - (%s) = (0 : Int) := by grind\n", hid, hiIntStr, loIntStr)
			} else {
				fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _\n", hnn, posStr)
				fmt.Fprintf(&sb, "have %s : (%s) - (%s) = ((%s : Nat) : Int) := by grind\n", hid, hiIntStr, loIntStr, posStr)
			}
			sb.WriteString("omega")
			return sb.String(), true
		}

		// General cone/SOS path: split diffNat = pPos - pNeg with zero Nat subtraction.
		pPos, pNeg, okSplit := splitIntRatPoly(diffNat)
		if !okSplit {
			continue
		}
		posNode := ratPolyToNatArithNode(pPos)
		negNode := ratPolyToNatArithNode(pNeg)
		innerProof, okInner := synthPolyInequalityCore(natVars, negNode, posNode, pNeg, pPos, false)
		if !okInner {
			continue
		}

		posStr := renderQuotArith(posNode, natIdMap, false)
		negStr := renderQuotArith(negNode, natIdMap, false)
		hNat := freshLocalName("_hnat", used)
		hLe := freshLocalName("_hle", used)
		hId := freshLocalName("_hid", used)

		var sb strings.Builder
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ≤ %s := by\n", hNat, strings.Join(natVars, " "), negStr, posStr)
		sb.WriteString(indentBlock(innerProof, "  "))
		sb.WriteByte('\n')
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
		for _, rc := range rcasesLines {
			sb.WriteString(rc)
			sb.WriteByte('\n')
		}
		emitObtainLines(&sb)
		fmt.Fprintf(&sb, "have %s : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr (%s %s)\n",
			hLe, negStr, posStr, hNat, strings.Join(natVars, " "))
		fmt.Fprintf(&sb, "have %s : (%s) - (%s) = ((%s : Nat) : Int) - ((%s : Nat) : Int) := by grind\n",
			hId, hiIntStr, loIntStr, posStr, negStr)
		sb.WriteString("omega")
		return sb.String(), true
	}
	return "", false
}

// extractPureLinearVarCoeff reports whether varName appears ONLY as a pure
// degree-1 monomial `c * varName` (no higher powers and no cross-products with
// other variables) inside p, returning its exact integer coefficient c.
func extractPureLinearVarCoeff(p *ratPoly, varName string) (*big.Int, bool) {
	vIdx := -1
	for i, v := range p.vars {
		if v == varName {
			vIdx = i
			break
		}
	}
	if vIdx < 0 {
		return nil, false
	}
	nv := len(p.vars)
	var coeff *big.Int
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		ev := exps[vIdx]
		if ev == 0 {
			continue
		}
		if ev != 1 {
			return nil, false
		}
		for i, e := range exps {
			if i != vIdx && e != 0 {
				return nil, false
			}
		}
		if !c.IsInt() {
			return nil, false
		}
		coeff = new(big.Int).Set(c.Num())
	}
	if coeff == nil || coeff.Sign() == 0 {
		return nil, false
	}
	return coeff, true
}

// synthPolyEqChainInequality handles Nat and Int polynomial inequalities with
// defining equality hypotheses (`n = a + b` or `a + b = n`) and/or linear-target
// inequality chaining (`e ≤ a * b` -> `4 * e ≤ 4 * a * b ≤ (a + b)^2 = n^2`).
func synthPolyEqChainInequality(order []string, body propNode, isInt bool, baseUsed map[string]bool) (string, bool) {
	used := make(map[string]bool, len(baseUsed)+16)
	for k, v := range baseUsed {
		used[k] = v
	}
	topHypNames, rcasesLines, hyps, cmp, allCmp, ok := peelAllCmpHyps(body, used)
	if !ok || !allCmp || len(topHypNames) == 0 {
		return "", false
	}
	loNode, hiNode, okCmp := normalizeCmpToLe(cmp, isInt)
	if !okCmp {
		return "", false
	}
	pLo, okL := arithToRatPoly(loNode, order)
	pHi, okR := arithToRatPoly(hiNode, order)
	if !okL || !okR {
		return "", false
	}

	orderSet := make(map[string]bool, len(order))
	for _, v := range order {
		orderSet[v] = true
	}

	// Step 1: Collect defining equalities `v = E` (or `E = v` with v not in E)
	// and inequality hypotheses `L ≤ R`.
	type defEq struct {
		hypName string
		target  string
		rhs     *ratPoly
	}
	type ineqItem struct {
		hypName string
		loNode  arithNode
		hiNode  arithNode
		pLo     *ratPoly
		pHi     *ratPoly
		used    bool
	}
	var defEqs []defEq
	var ineqs []ineqItem
	maxDeg := pLo.totalDegree()
	if pHi.totalDegree() > maxDeg {
		maxDeg = pHi.totalDegree()
	}

	for _, h := range hyps {
		if h.cmp.op == tokEq {
			pHL, ok1 := arithToRatPoly(h.cmp.left, order)
			pHR, ok2 := arithToRatPoly(h.cmp.right, order)
			if !ok1 || !ok2 {
				continue
			}
			if pHL.totalDegree() > maxDeg {
				maxDeg = pHL.totalDegree()
			}
			if pHR.totalDegree() > maxDeg {
				maxDeg = pHR.totalDegree()
			}
			if vr, okV := h.cmp.left.(varRef); okV && orderSet[vr.name] && !arithNodeContainsVar(h.cmp.right, vr.name) {
				defEqs = append(defEqs, defEq{hypName: h.hypName, target: vr.name, rhs: pHR})
			} else if vr, okV := h.cmp.right.(varRef); okV && orderSet[vr.name] && !arithNodeContainsVar(h.cmp.left, vr.name) {
				defEqs = append(defEqs, defEq{hypName: h.hypName, target: vr.name, rhs: pHL})
			}
			continue
		}
		hLo, hHi, okI := normalizeCmpToLe(h.cmp, isInt)
		if !okI {
			continue
		}
		pHL, ok1 := arithToRatPoly(hLo, order)
		pHR, ok2 := arithToRatPoly(hHi, order)
		if !ok1 || !ok2 {
			continue
		}
		if pHL.totalDegree() > maxDeg {
			maxDeg = pHL.totalDegree()
		}
		if pHR.totalDegree() > maxDeg {
			maxDeg = pHR.totalDegree()
		}
		ineqs = append(ineqs, ineqItem{hypName: h.hypName, loNode: hLo, hiNode: hHi, pLo: pHL, pHi: pHR})
	}

	// Never hijack linear-only claims (keep them for omega/escalation).
	if maxDeg < 2 {
		return "", false
	}
	if len(defEqs) == 0 && len(ineqs) == 0 {
		return "", false
	}

	// Step 2: Apply acyclic defining equality substitutions into diff and ineqs.
	substMap := make(map[string]*ratPoly, len(order))
	for i, v := range order {
		vp := newRatPoly(order)
		e := make([]int, len(order))
		e[i] = 1
		vp.setExp(e, big.NewRat(1, 1))
		substMap[v] = vp
	}
	var usedEqHyps []string
	eliminated := make(map[string]bool)
	applySubMap := func(p *ratPoly) *ratPoly {
		subs := make([]*ratPoly, len(order))
		for i, v := range order {
			subs[i] = substMap[v]
		}
		return substituteRatPoly(p, order, subs)
	}
	for _, eq := range defEqs {
		if eliminated[eq.target] {
			continue
		}
		curRHS := applySubMap(eq.rhs)
		// Ensure acyclicity: target must not occur in curRHS.
		cyclic := false
		for _, uv := range ratPolyUsedVars(curRHS) {
			if uv == eq.target {
				cyclic = true
				break
			}
		}
		if cyclic {
			continue
		}
		substMap[eq.target] = curRHS
		// Propagate into existing entries of substMap.
		for k, mp := range substMap {
			if k != eq.target {
				substMap[k] = applySubMap(mp)
			}
		}
		eliminated[eq.target] = true
		usedEqHyps = append(usedEqHyps, eq.hypName)
	}

	diff := applySubMap(pHi.sub(pLo))
	subIneqDiffs := make([]*ratPoly, len(ineqs))
	for i, iq := range ineqs {
		subIneqDiffs[i] = applySubMap(iq.pHi.sub(iq.pLo)) // >= 0
	}

	// Step 3: Iteratively eliminate variables that appear purely linearly in diff
	// using a matching inequality hypothesis `A * v ≤ B` (when coeff(v) < 0) or
	// `B ≤ A * v` (when coeff(v) > 0).
	type elimStep struct {
		ineqIdx int
		mult    *big.Int // positive multiplier on (pHi - pLo) of this ineq
	}
	var elimSteps []elimStep
	scale := big.NewInt(1)
	didChange := len(usedEqHyps) > 0

	for round := 0; round < len(order); round++ {
		progressed := false
		for _, v := range ratPolyUsedVars(diff) {
			cDiff, okLin := extractPureLinearVarCoeff(diff, v)
			if !okLin {
				continue
			}
			// Look for an unused inequality where v appears purely linearly with opposite sign!
			// Note: diff = cDiff * v + rest >= 0, ineq = cIneq * v + B >= 0.
			// We want `a * diff - k * ineq` to cancel v with `a > 0, k > 0`, which
			// requires cDiff and cIneq to have the SAME sign!
			// Example: diff = (a+b)^2 - 4*e (cDiff = -4), ineq = a*b - e (cIneq = -1):
			//   1 * diff - 4 * ineq = (a+b)^2 - 4*a*b >= 0!
			//   So `1 * diff = 4 * ineq + ((a+b)^2 - 4*a*b)`!
			bestIdx := -1
			var bestA, bestK *big.Int
			for idx, iq := range ineqs {
				if iq.used {
					continue
				}
				cIneq, okILin := extractPureLinearVarCoeff(subIneqDiffs[idx], v)
				if !okILin {
					continue
				}
				if cDiff.Sign() != cIneq.Sign() {
					continue
				}
				absD := new(big.Int).Abs(cDiff)
				absI := new(big.Int).Abs(cIneq)
				g := new(big.Int).GCD(nil, nil, absD, absI)
				aMul := new(big.Int).Quo(absI, g) // multiplier on diff
				kMul := new(big.Int).Quo(absD, g) // multiplier on ineq
				// Prefer hypotheses that actually eliminate a variable cleanly (especially nonlinear B).
				if bestIdx == -1 || subIneqDiffs[idx].totalDegree() > subIneqDiffs[bestIdx].totalDegree() {
					bestIdx = idx
					bestA = aMul
					bestK = kMul
				}
			}
			if bestIdx < 0 {
				continue
			}

			// Update: scale *= bestA; existing elimSteps mult *= bestA;
			// add (bestIdx, bestK); diff = bestA * diff - bestK * subIneqDiffs[bestIdx].
			scale.Mul(scale, bestA)
			for j := range elimSteps {
				elimSteps[j].mult.Mul(elimSteps[j].mult, bestA)
			}
			elimSteps = append(elimSteps, elimStep{ineqIdx: bestIdx, mult: bestK})
			ineqs[bestIdx].used = true
			diff = diff.mul(newRatPolyConst(order, new(big.Rat).SetInt(bestA))).sub(
				subIneqDiffs[bestIdx].mul(newRatPolyConst(order, new(big.Rat).SetInt(bestK))),
			)
			didChange = true
			progressed = true
			break
		}
		if !progressed {
			break
		}
	}

	if !didChange {
		return "", false
	}

	// Step 4: Prove the reduced polynomial inequality `diff >= 0` over its active vars.
	activeVars := ratPolyUsedVars(diff)
	if len(activeVars) > 8 {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	renderAsInt := func(n arithNode) string {
		s := renderQuotArith(n, idMap, isInt)
		if isInt {
			return s
		}
		return fmt.Sprintf("((%s : Nat) : Int)", s)
	}

	loInt := renderAsInt(loNode)
	hiInt := renderAsInt(hiNode)

	// Build residual proof for `redDiff >= 0`.
	var preLemma string
	var residualIntExpr string
	var residualNonnegLines []string

	if len(diff.terms) == 0 {
		residualIntExpr = "(0 : Int)"
	} else if !isInt {
		redP, okRest := restrictRatPoly(diff, activeVars)
		if !okRest {
			return "", false
		}
		if isIntPolyAllNonneg(redP) {
			posNode := ratPolyToNatArithNode(redP)
			actId := make(map[string]string, len(activeVars))
			for _, v := range activeVars {
				actId[v] = v
			}
			posStr := renderQuotArith(posNode, actId, false)
			residualIntExpr = fmt.Sprintf("((%s : Nat) : Int)", posStr)
			hnn := freshLocalName("_hnn", used)
			residualNonnegLines = append(residualNonnegLines,
				fmt.Sprintf("have %s : (0 : Int) ≤ %s := Int.natCast_nonneg _", hnn, residualIntExpr))
		} else {
			pPos, pNeg, okSp := splitIntRatPoly(redP)
			if !okSp {
				return "", false
			}
			posNode := ratPolyToNatArithNode(pPos)
			negNode := ratPolyToNatArithNode(pNeg)
			innerProof, okInner := synthPolyInequalityCore(activeVars, negNode, posNode, pNeg, pPos, false)
			if !okInner {
				return "", false
			}
			actId := make(map[string]string, len(activeVars))
			for _, v := range activeVars {
				actId[v] = v
			}
			posStr := renderQuotArith(posNode, actId, false)
			negStr := renderQuotArith(negNode, actId, false)
			hRed := freshLocalName("_hred", used)
			hLe := freshLocalName("_hle_r", used)
			preLemma = fmt.Sprintf("have %s : ∀ %s : Nat, %s ≤ %s := by\n%s\n",
				hRed, strings.Join(activeVars, " "), negStr, posStr, indentBlock(innerProof, "  "))
			residualIntExpr = fmt.Sprintf("(((%s : Nat) : Int) - ((%s : Nat) : Int))", posStr, negStr)
			residualNonnegLines = append(residualNonnegLines,
				fmt.Sprintf("have %s : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr (%s %s)",
					hLe, negStr, posStr, hRed, strings.Join(activeVars, " ")))
		}
	} else {
		// Signed Int residual: try global SOS first, then lift remaining Int lower bounds to Nat.
		redP, okRest := restrictRatPoly(diff, activeVars)
		if !okRest {
			return "", false
		}
		pPos, pNeg, okSp := splitIntRatPoly(redP)
		if !okSp {
			return "", false
		}
		posNode := ratPolyToNatArithNode(pPos)
		negNode := ratPolyToNatArithNode(pNeg)
		actId := make(map[string]string, len(activeVars))
		for _, v := range activeVars {
			actId[v] = v
		}
		posStr := renderQuotArith(posNode, actId, true)
		negStr := renderQuotArith(negNode, actId, true)

		if innerSOS, okSOS := synthSOSLeanProof(activeVars, negNode, posNode, redP, true); okSOS {
			hRed := freshLocalName("_hred", used)
			hLe := freshLocalName("_hle_r", used)
			preLemma = fmt.Sprintf("have %s : ∀ %s : Int, (%s) ≤ (%s) := by\n%s\n",
				hRed, strings.Join(activeVars, " "), negStr, posStr, indentBlock(innerSOS, "  "))
			residualIntExpr = fmt.Sprintf("((%s) - (%s))", posStr, negStr)
			residualNonnegLines = append(residualNonnegLines,
				fmt.Sprintf("have %s : (%s) ≤ (%s) := %s %s", hLe, negStr, posStr, hRed, strings.Join(activeVars, " ")))
		} else {
			// Check if remaining Int lower bounds cover activeVars.
			constBounds, _ := extractIntVarConstLowerBounds(order, hyps)
			allBounded := true
			for _, v := range activeVars {
				if _, okB := constBounds[v]; !okB {
					allBounded = false
					break
				}
			}
			if !allBounded {
				return "", false
			}
			// Lift activeVars via Int.eq_ofNat_of_zero_le using their lower bounds.
			natVars := make([]string, len(activeVars))
			for i := range activeVars {
				natVars[i] = freshLocalName(fmt.Sprintf("_rn%d", i), used)
			}
			subs := make([]*ratPoly, len(activeVars))
			for i, v := range activeVars {
				sp := newRatPoly(natVars)
				e := make([]int, len(natVars))
				e[i] = 1
				sp.setExp(e, big.NewRat(1, 1))
				if sh := constBounds[v]; sh.Sign() != 0 {
					sp.addExp(make([]int, len(natVars)), new(big.Rat).SetInt(sh))
				}
				subs[i] = sp
			}
			diffNat := substituteRatPoly(redP, natVars, subs)
			natId := make(map[string]string, len(natVars))
			for _, nv := range natVars {
				natId[nv] = nv
			}
			for i, v := range activeVars {
				sh := constBounds[v]
				var shExpr string
				if sh.Sign() == 0 {
					shExpr = v
				} else if sh.Sign() > 0 {
					shExpr = fmt.Sprintf("%s - %s", v, sh.String())
				} else {
					shExpr = fmt.Sprintf("%s + %s", v, new(big.Int).Neg(sh).String())
				}
				hq := freshLocalName(fmt.Sprintf("_rheq%d", i), used)
				residualNonnegLines = append(residualNonnegLines,
					fmt.Sprintf("obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s by omega)", natVars[i], hq, shExpr))
			}
			if isIntPolyAllNonneg(diffNat) {
				pNode := ratPolyToNatArithNode(diffNat)
				pStr := renderQuotArith(pNode, natId, false)
				residualIntExpr = fmt.Sprintf("((%s : Nat) : Int)", pStr)
				hnn := freshLocalName("_hnn", used)
				residualNonnegLines = append(residualNonnegLines,
					fmt.Sprintf("have %s : (0 : Int) ≤ %s := Int.natCast_nonneg _", hnn, residualIntExpr))
			} else {
				pP, pN, okSp2 := splitIntRatPoly(diffNat)
				if !okSp2 {
					return "", false
				}
				pNNode := ratPolyToNatArithNode(pN)
				pPNode := ratPolyToNatArithNode(pP)
				innerNat, okIn := synthPolyInequalityCore(natVars, pNNode, pPNode, pN, pP, false)
				if !okIn {
					return "", false
				}
				pPStr := renderQuotArith(pPNode, natId, false)
				pNStr := renderQuotArith(pNNode, natId, false)
				hRed := freshLocalName("_hred", used)
				hLe := freshLocalName("_hle_r", used)
				preLemma = fmt.Sprintf("have %s : ∀ %s : Nat, %s ≤ %s := by\n%s\n",
					hRed, strings.Join(natVars, " "), pNStr, pPStr, indentBlock(innerNat, "  "))
				residualIntExpr = fmt.Sprintf("(((%s : Nat) : Int) - ((%s : Nat) : Int))", pPStr, pNStr)
				residualNonnegLines = append(residualNonnegLines,
					fmt.Sprintf("have %s : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr (%s %s)",
						hLe, pNStr, pPStr, hRed, strings.Join(natVars, " ")))
			}
		}
	}

	// Step 5: Assemble the complete, self-contained Lean 4 proof!
	var sb strings.Builder
	sb.WriteString(preLemma)
	fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
	for _, rc := range rcasesLines {
		sb.WriteString(rc)
		sb.WriteByte('\n')
	}
	if !isInt {
		for i, eqH := range usedEqHyps {
			hSub := freshLocalName(fmt.Sprintf("_heq_i%d", i), used)
			fmt.Fprintf(&sb, "have %s := congrArg Int.ofNat %s\n", hSub, eqH)
		}
	}
	var rhsTerms []string
	for i, es := range elimSteps {
		iq := ineqs[es.ineqIdx]
		iLoInt := renderAsInt(iq.loNode)
		iHiInt := renderAsInt(iq.hiNode)
		if !isInt {
			hCast := freshLocalName(fmt.Sprintf("_hle_h%d", i), used)
			fmt.Fprintf(&sb, "have %s : %s ≤ %s := Int.ofNat_le.mpr %s\n", hCast, iLoInt, iHiInt, iq.hypName)
		}
		term := fmt.Sprintf("(%s - %s)", iHiInt, iLoInt)
		if es.mult.Cmp(big.NewInt(1)) != 0 {
			term = fmt.Sprintf("(%s : Int) * %s", es.mult.String(), term)
		}
		rhsTerms = append(rhsTerms, term)
	}
	for _, ln := range residualNonnegLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	if residualIntExpr != "(0 : Int)" || len(rhsTerms) == 0 {
		rhsTerms = append(rhsTerms, residualIntExpr)
	}

	lhsExpr := fmt.Sprintf("(%s - %s)", hiInt, loInt)
	if scale.Cmp(big.NewInt(1)) != 0 {
		lhsExpr = fmt.Sprintf("(%s : Int) * %s", scale.String(), lhsExpr)
	}
	hId := freshLocalName("_hid", used)
	fmt.Fprintf(&sb, "have %s : %s = %s := by grind\n", hId, lhsExpr, strings.Join(rhsTerms, " + "))
	if isInt {
		sb.WriteString("omega")
	} else {
		hFin := freshLocalName("_hfin", used)
		fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hFin, loInt, hiInt)
		fmt.Fprintf(&sb, "exact Int.ofNat_le.mp %s", hFin)
	}
	return sb.String(), true
}

// ============================================================================
// Engine 4D: Finite-Sum Cauchy-Schwarz Quadratic Degree-Sum Reduction
// ============================================================================

// flattenAddTerms decomposes an additive tree `t1 + t2 + ... + tk` into its leaf terms.
func flattenAddTerms(node arithNode) []arithNode {
	if b, ok := node.(binArith); ok && b.op == tokPlus {
		return append(flattenAddTerms(b.left), flattenAddTerms(b.right)...)
	}
	return []arithNode{node}
}

// matchUnitVarSum checks whether node is a sum of distinct binder variables
// `d_1 + d_2 + ... + d_k` with k >= 2, returning the variable names in order.
func matchUnitVarSum(node arithNode, orderSet map[string]bool) ([]string, bool) {
	terms := flattenAddTerms(node)
	if len(terms) < 2 {
		return nil, false
	}
	seen := make(map[string]bool, len(terms))
	out := make([]string, 0, len(terms))
	for _, t := range terms {
		v, ok := t.(varRef)
		if !ok || !orderSet[v.name] || seen[v.name] {
			return nil, false
		}
		seen[v.name] = true
		out = append(out, v.name)
	}
	return out, true
}

// matchAffineSingleVar matches `c * v + b` (with integer c > 0 and integer b)
// on a single binder variable v.
func matchAffineSingleVar(node arithNode, order []string) (vName string, cVal, bVal *big.Int, ok bool) {
	p, okP := arithToRatPoly(node, order)
	if !okP || p.totalDegree() != 1 {
		return "", nil, nil, false
	}
	uv := ratPolyUsedVars(p)
	if len(uv) != 1 {
		return "", nil, nil, false
	}
	vName = uv[0]
	vIdx := -1
	for i, o := range order {
		if o == vName {
			vIdx = i
			break
		}
	}
	eV := make([]int, len(order))
	eV[vIdx] = 1
	cR := p.terms[monoKey(eV)]
	if cR == nil || !cR.IsInt() || cR.Sign() <= 0 {
		return "", nil, nil, false
	}
	bVal = big.NewInt(0)
	if bR, hasB := p.terms[monoKey(make([]int, len(order)))]; hasB && bR != nil {
		if !bR.IsInt() {
			return "", nil, nil, false
		}
		bVal = new(big.Int).Set(bR.Num())
	}
	return vName, new(big.Int).Set(cR.Num()), bVal, true
}

// matchCherryTerm checks if node is `v * (v - 1)` or `(v - 1) * v` (for Nat or Int).
func matchCherryTerm(node arithNode, varSet map[string]bool) (string, bool) {
	b, ok := node.(binArith)
	if !ok || b.op != tokStar {
		return "", false
	}
	checkPair := func(varSide, subSide arithNode) (string, bool) {
		v, okV := varSide.(varRef)
		if !okV || !varSet[v.name] {
			return "", false
		}
		sub, okS := subSide.(binArith)
		if !okS || sub.op != tokMinus {
			return "", false
		}
		v2, okV2 := sub.left.(varRef)
		lit, okL := sub.right.(intLit)
		if !okV2 || !okL || v2.name != v.name || lit.val.Cmp(big.NewInt(1)) != 0 {
			return "", false
		}
		return v.name, true
	}
	if name, ok := checkPair(b.left, b.right); ok {
		return name, true
	}
	return checkPair(b.right, b.left)
}

// matchSquareTerm checks if node is `v * v` or `v ^ 2`.
func matchSquareTerm(node arithNode, varSet map[string]bool) (string, bool) {
	b, ok := node.(binArith)
	if !ok {
		return "", false
	}
	if b.op == tokStar {
		v1, ok1 := b.left.(varRef)
		v2, ok2 := b.right.(varRef)
		if ok1 && ok2 && v1.name == v2.name && varSet[v1.name] {
			return v1.name, true
		}
	}
	if b.op == tokCaret {
		v1, ok1 := b.left.(varRef)
		lit, ok2 := b.right.(intLit)
		if ok1 && ok2 && lit.val.Cmp(big.NewInt(2)) == 0 && varSet[v1.name] {
			return v1.name, true
		}
	}
	return "", false
}

// matchUniformQuadSum checks whether node is either a cherry sum
// `∑_{v ∈ dVars} v * (v - 1)` (isCherry=true) or a direct square sum
// `∑_{v ∈ dVars} v^2` (isCherry=false), optionally scaled by a uniform positive
// integer factor `w`, covering every variable in dVars exactly once.
func matchUniformQuadSum(node arithNode, dVars []string) (isCherry bool, weight *big.Int, ok bool) {
	dSet := make(map[string]bool, len(dVars))
	for _, v := range dVars {
		dSet[v] = true
	}
	tryTerms := func(terms []arithNode, w *big.Int) (bool, *big.Int, bool) {
		if len(terms) != len(dVars) {
			return false, nil, false
		}
		// Try cherry sum first.
		seenC := make(map[string]bool, len(dVars))
		allCherry := true
		for _, t := range terms {
			v, okC := matchCherryTerm(t, dSet)
			if !okC || seenC[v] {
				allCherry = false
				break
			}
			seenC[v] = true
		}
		if allCherry && len(seenC) == len(dVars) {
			return true, w, true
		}
		// Try direct square sum.
		seenS := make(map[string]bool, len(dVars))
		allSq := true
		for _, t := range terms {
			v, okS := matchSquareTerm(t, dSet)
			if !okS || seenS[v] {
				allSq = false
				break
			}
			seenS[v] = true
		}
		if allSq && len(seenS) == len(dVars) {
			return false, w, true
		}
		return false, nil, false
	}

	if ic, w, ok := tryTerms(flattenAddTerms(node), big.NewInt(1)); ok {
		return ic, w, true
	}
	if b, isMul := node.(binArith); isMul && b.op == tokStar {
		if lit, okL := b.left.(intLit); okL && lit.val.Sign() > 0 {
			if ic, w, ok := tryTerms(flattenAddTerms(b.right), new(big.Int).Set(lit.val)); ok {
				return ic, w, true
			}
		}
		if lit, okR := b.right.(intLit); okR && lit.val.Sign() > 0 {
			if ic, w, ok := tryTerms(flattenAddTerms(b.left), new(big.Int).Set(lit.val)); ok {
				return ic, w, true
			}
		}
	}
	return false, nil, false
}

// synthCauchySchwarzDegreeSum proves finite-sum degree/cherry-count upper bounds
// such as `∑_{i=1}^k d_i = c*e + b → ∑_{i=1}^k d_i*(d_i-1) ≤ C → e ≤ B` (and
// direct sum-of-squares bounds `∑ d_i^2 ≤ C → e ≤ B`) via exact Cauchy-Schwarz
// `k * ∑ d_i^2 - (∑ d_i)^2 = ∑_{i<j} (d_i - d_j)^2 ≥ 0` + exact quadratic
// contradiction at `e = eMax + 1 + t`.
func synthCauchySchwarzDegreeSum(stmt string) (string, bool) {
	if strings.Contains(stmt, "%") || strings.Contains(stmt, "∣") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noether") ||
		(!strings.Contains(stmt, "→") && !strings.Contains(stmt, "->")) {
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
	wantType := "Nat"
	if isInt {
		wantType = "Int"
	}
	order, err := p.parseQuantifiersOfType(wantType)
	if err != nil || len(order) < 3 || len(order) > 13 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	used := make(map[string]bool, len(order)+32)
	for _, v := range order {
		used[v] = true
	}
	topHypNames, rcasesLines, hyps, conc, allCmp, ok := peelAllCmpHyps(body, used)
	if !ok || !allCmp || len(hyps) < 2 {
		return "", false
	}

	// Conclusion must be an upper bound on a single target variable `A_c * e ≤ B_c` (with A_c > 0).
	cLo, cHi, okC := normalizeCmpToLe(conc, isInt)
	if !okC || arithNodeHasAnyVar(cHi) {
		return "", false
	}
	rhsConcl, errEval := cHi.eval(map[string]*big.Int{})
	if errEval != nil {
		return "", false
	}
	eVar, aConcl, bConcl, okAff := matchAffineSingleVar(cLo, order)
	if !okAff {
		return "", false
	}
	// aConcl * e + bConcl <= rhsConcl  <=>  aConcl * e <= rhsConcl - bConcl.
	numBound := new(big.Int).Sub(rhsConcl, bConcl)
	// Floor division for eMax = floor(numBound / aConcl), eMin = eMax + 1.
	eMax, rem := new(big.Int).QuoRem(numBound, aConcl, new(big.Int))
	if rem.Sign() < 0 {
		eMax.Sub(eMax, big.NewInt(1))
	}
	eMin := new(big.Int).Add(eMax, big.NewInt(1))
	if !isInt && eMin.Sign() < 0 {
		return "", false
	}

	orderSet := make(map[string]bool, len(order))
	for _, v := range order {
		orderSet[v] = true
	}

	// Find a sum hypothesis `∑_{i=1}^k d_i = c_e * e + b_e` (or `c_e * e + b_e ≤ ∑ d_i`)
	// paired with a quadratic sum bound `w * ∑ d_i*(d_i-1) ≤ C` or `w * ∑ d_i^2 ≤ C`.
	for si, sh := range hyps {
		var sumSide, affSide arithNode
		var sumIsEq bool
		if sh.cmp.op == tokEq {
			sumIsEq = true
			if _, okL := matchUnitVarSum(sh.cmp.left, orderSet); okL {
				sumSide, affSide = sh.cmp.left, sh.cmp.right
			} else if _, okR := matchUnitVarSum(sh.cmp.right, orderSet); okR {
				sumSide, affSide = sh.cmp.right, sh.cmp.left
			} else {
				continue
			}
		} else {
			hLo, hHi, okI := normalizeCmpToLe(sh.cmp, isInt)
			if !okI {
				continue
			}
			// Require affSide ≤ sumSide so S ≤ ∑ d_i.
			if _, okHi := matchUnitVarSum(hHi, orderSet); okHi {
				affSide, sumSide = hLo, hHi
			} else {
				continue
			}
		}

		dVars, okSum := matchUnitVarSum(sumSide, orderSet)
		if !okSum {
			continue
		}
		affVar, cE, bE, okAffS := matchAffineSingleVar(affSide, order)
		if !okAffS || affVar != eVar {
			continue
		}
		// Ensure eVar is distinct from all dVars.
		eInD := false
		for _, dv := range dVars {
			if dv == eVar {
				eInD = true
				break
			}
		}
		if eInD {
			continue
		}

		kBig := big.NewInt(int64(len(dVars)))
		// S_0 = cE * eMin + bE.
		s0 := new(big.Int).Add(new(big.Int).Mul(cE, eMin), bE)
		if s0.Sign() < 0 {
			continue
		}

		for qi, qh := range hyps {
			if qi == si {
				continue
			}
			qLo, qHi, okQ := normalizeCmpToLe(qh.cmp, isInt)
			if !okQ || arithNodeHasAnyVar(qHi) {
				continue
			}
			cCap, errCap := qHi.eval(map[string]*big.Int{})
			if errCap != nil || cCap.Sign() < 0 {
				continue
			}
			isCherry, wBig, okMatch := matchUniformQuadSum(qLo, dVars)
			if !okMatch {
				continue
			}
			// For inequality sum `S ≤ ∑ d_i` with cherry sum, we need S >= k/2 so
			// f(x) = w*x^2 - k*w*x is increasing for x >= S_0.
			delta := big.NewInt(0)
			if isCherry {
				delta = big.NewInt(1)
			}

			// Exact contradiction quadratic at e = eMin + t (t >= 0):
			//   Q(t) = w*(s0 + cE*t)^2 - k*(cCap + delta*w*(s0 + cE*t))
			//        = q2*t^2 + q1*t + q0.
			q2 := new(big.Int).Mul(wBig, new(big.Int).Mul(cE, cE))
			twoS0MinusDK := new(big.Int).Sub(new(big.Int).Mul(big.NewInt(2), s0), new(big.Int).Mul(delta, kBig))
			q1 := new(big.Int).Mul(new(big.Int).Mul(wBig, cE), twoS0MinusDK)
			q0 := new(big.Int).Mul(wBig, new(big.Int).Mul(s0, s0))
			q0.Sub(q0, new(big.Int).Mul(kBig, cCap))
			q0.Sub(q0, new(big.Int).Mul(new(big.Int).Mul(delta, kBig), new(big.Int).Mul(wBig, s0)))

			if q2.Sign() <= 0 || q1.Sign() < 0 || q0.Sign() <= 0 {
				continue
			}
			// If sum hypothesis is an inequality (not equality), ensure 2*S_0 >= delta*k
			// so x -> w*x^2 - delta*k*w*x is monotone nondecreasing on [S_0, ∞).
			if !sumIsEq && twoS0MinusDK.Sign() < 0 {
				continue
			}

			// Emit clean pure-core Lean 4 proof!
			dInts := make([]string, len(dVars))
			for i, dv := range dVars {
				if isInt {
					dInts[i] = dv
				} else {
					dInts[i] = fmt.Sprintf("(%s : Int)", dv)
				}
			}
			eInt := eVar
			if !isInt {
				eInt = fmt.Sprintf("(%s : Int)", eVar)
			}
			sumDInt := "(" + strings.Join(dInts, " + ") + ")"
			sqParts := make([]string, len(dVars))
			for i, di := range dInts {
				sqParts[i] = fmt.Sprintf("(%s * %s)", di, di)
			}
			sumSqInt := "(" + strings.Join(sqParts, " + ") + ")"
			var pairDiffSq []string
			var pairDiffArgs []string
			for i := 0; i < len(dVars); i++ {
				for j := i + 1; j < len(dVars); j++ {
					arg := fmt.Sprintf("(%s - %s)", dInts[i], dInts[j])
					pairDiffArgs = append(pairDiffArgs, arg)
					pairDiffSq = append(pairDiffSq, fmt.Sprintf("(%s * %s)", arg, arg))
				}
			}
			affInt := fmt.Sprintf("((%s : Int) * %s + (%s : Int))", cE.String(), eInt, bE.String())
			if bE.Sign() == 0 {
				affInt = fmt.Sprintf("((%s : Int) * %s)", cE.String(), eInt)
			}

			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}

			// Step 1: Bound `w * ∑ d_i^2 ≤ C + delta * w * ∑ d_i` in Int.
			hSqLe := freshLocalName("_hsq_le", used)
			wPrefix := ""
			if wBig.Cmp(big.NewInt(1)) != 0 {
				wPrefix = fmt.Sprintf("(%s : Int) * ", wBig.String())
			}
			var quadRHSInt string
			if isCherry {
				quadRHSInt = fmt.Sprintf("((%s : Int) + %s%s)", cCap.String(), wPrefix, sumDInt)
			} else {
				quadRHSInt = fmt.Sprintf("(%s : Int)", cCap.String())
			}

			if !isInt {
				if isCherry {
					hCh := freshLocalName("_hch", used)
					fmt.Fprintf(&sb, "have %s : ∀ _x : Nat, _x * (_x - 1) + _x = _x * _x := fun _x => by\n", hCh)
					sb.WriteString("  cases _x with\n")
					sb.WriteString("  | zero => rfl\n")
					sb.WriteString("  | succ _m => simp only [Nat.add_sub_cancel]; apply Int.ofNat.inj; grind\n")
					for i, dv := range dVars {
						hdi := freshLocalName(fmt.Sprintf("_hd%d", i), used)
						fmt.Fprintf(&sb, "have %s := %s %s\n", hdi, hCh, dv)
					}
				}
				natSqParts := make([]string, len(dVars))
				for i, dv := range dVars {
					natSqParts[i] = fmt.Sprintf("%s * %s", dv, dv)
				}
				natSqSum := "(" + strings.Join(natSqParts, " + ") + ")"
				natLinSum := "(" + strings.Join(dVars, " + ") + ")"
				wNatPrefix := ""
				if wBig.Cmp(big.NewInt(1)) != 0 {
					wNatPrefix = fmt.Sprintf("%s * ", wBig.String())
				}
				hSqNat := freshLocalName("_hsq_nat", used)
				if isCherry {
					fmt.Fprintf(&sb, "have %s : %s%s ≤ %s + %s%s := by omega\n",
						hSqNat, wNatPrefix, natSqSum, cCap.String(), wNatPrefix, natLinSum)
				} else {
					// Handle `d_i ^ 2` vs `d_i * d_i` seamlessly via grind on Int cast.
					fmt.Fprintf(&sb, "have %s : %s%s ≤ %s := by\n", hSqNat, wNatPrefix, natSqSum, cCap.String())
					fmt.Fprintf(&sb, "  have _hqi := Int.ofNat_le.mpr %s\n", qh.hypName)
					fmt.Fprintf(&sb, "  have _hqs : ((%s%s : Nat) : Int) ≤ (%s : Int) := by grind\n", wNatPrefix, natSqSum, cCap.String())
					sb.WriteString("  exact Int.ofNat_le.mp _hqs\n")
				}
				fmt.Fprintf(&sb, "have %s : %s%s ≤ %s := by\n", hSqLe, wPrefix, sumSqInt, quadRHSInt)
				fmt.Fprintf(&sb, "  have _hc := Int.ofNat_le.mpr %s\n", hSqNat)
				sb.WriteString("  grind\n")
			} else {
				fmt.Fprintf(&sb, "have %s : %s%s ≤ %s := by\n", hSqLe, wPrefix, sumSqInt, quadRHSInt)
				fmt.Fprintf(&sb, "  have _hid_q : %s%s - %s = (%s) - (%s) := by grind\n",
					wPrefix, sumSqInt, quadRHSInt, renderQuotArith(qLo, map[string]string{}, true), renderQuotArith(qHi, map[string]string{}, true))
				sb.WriteString("  omega\n")
			}

			// Step 2: Exact Cauchy-Schwarz `k * ∑ d_i^2 - (∑ d_i)^2 = ∑_{i<j} (d_i - d_j)^2 ≥ 0`.
			hCsId := freshLocalName("_hcs_id", used)
			hSq0 := freshLocalName("_hsq0", used)
			hCs := freshLocalName("_hcs", used)
			fmt.Fprintf(&sb, "have %s : (%s : Int) * %s - %s * %s = %s := by grind only\n",
				hCsId, kBig.String(), sumSqInt, sumDInt, sumDInt, strings.Join(pairDiffSq, " + "))
			fmt.Fprintf(&sb, "have %s : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n", hSq0)
			sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
			sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
			sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
			fmt.Fprintf(&sb, "have %s : %s * %s ≤ (%s : Int) * %s := by\n",
				hCs, sumDInt, sumDInt, kBig.String(), sumSqInt)
			for i, arg := range pairDiffArgs {
				pName := freshLocalName(fmt.Sprintf("_p%d", i), used)
				fmt.Fprintf(&sb, "  have %s := %s %s\n", pName, hSq0, arg)
			}
			sb.WriteString("  omega\n")

			// Step 3: Lift sum hypothesis `∑ d_i = (or ≥) cE * e + bE` to Int.
			hSumI := freshLocalName("_hsum_i", used)
			if sumIsEq {
				if !isInt {
					fmt.Fprintf(&sb, "have %s : %s = %s := by\n  have _hs := congrArg Int.ofNat %s\n  grind\n", hSumI, sumDInt, affInt, sh.hypName)
				} else {
					fmt.Fprintf(&sb, "have %s : %s = %s := by grind\n", hSumI, sumDInt, affInt)
				}
			} else {
				if !isInt {
					fmt.Fprintf(&sb, "have %s : %s ≤ %s := by\n  have _hs := Int.ofNat_le.mpr %s\n  grind\n", hSumI, affInt, sumDInt, sh.hypName)
				} else {
					fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hSumI, affInt, sumDInt)
				}
			}

			// Step 4: Case split `e ≤ eMax` vs `eMin ≤ e`; in the latter, `e = eMin + t` yields exact quadratic contradiction!
			hLeCase := freshLocalName("_hle", used)
			tVar := freshLocalName("_t", used)
			hT := freshLocalName("_ht", used)
			hTI := freshLocalName("_ht_i", used)
			hNN := freshLocalName("_hnn", used)
			hQuad := freshLocalName("_hquad", used)
			if !isInt {
				fmt.Fprintf(&sb, "by_cases %s : %s ≤ %s\n", hLeCase, eVar, eMax.String())
			} else {
				fmt.Fprintf(&sb, "by_cases %s : %s ≤ (%s : Int)\n", hLeCase, eVar, eMax.String())
			}
			sb.WriteString("· omega\n")
			if !isInt {
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le (show %s ≤ %s by omega)\n", tVar, hT, eMin.String(), eVar)
				fmt.Fprintf(&sb, "  have %s : %s = (%s : Int) + (%s : Int) := by\n    have _h := congrArg Int.ofNat %s\n    grind\n",
					hTI, eInt, eMin.String(), tVar, hT)
			} else {
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s - (%s : Int) by omega)\n",
					tVar, hTI, eVar, eMin.String())
			}
			fmt.Fprintf(&sb, "  have %s : (0 : Int) ≤ (%s : Int) * (%s : Int) := Int.mul_nonneg (Int.natCast_nonneg %s) (Int.natCast_nonneg %s)\n",
				hNN, tVar, tVar, tVar, tVar)

			if sumIsEq {
				fmt.Fprintf(&sb, "  have %s : %s(%s * %s) - (%s : Int) * %s = (%s : Int) * ((%s : Int) * (%s : Int)) + (%s : Int) * (%s : Int) + (%s : Int) := by grind\n",
					hQuad, wPrefix, sumDInt, sumDInt, kBig.String(), quadRHSInt,
					q2.String(), tVar, tVar, q1.String(), tVar, q0.String())
				sb.WriteString("  omega")
			} else {
				// Inequality sum: lift `s0 + cE*t ≤ ∑ d_i` via `u = ∑ d_i - (cE*e + bE) ≥ 0`.
				uVar := freshLocalName("_u", used)
				hUI := freshLocalName("_hu_i", used)
				hU2 := freshLocalName("_hu2", used)
				hUT := freshLocalName("_hut", used)
				fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s - %s by omega)\n", uVar, hUI, sumDInt, affInt)
				fmt.Fprintf(&sb, "  have %s : (0 : Int) ≤ (%s : Int) * (%s : Int) := Int.mul_nonneg (Int.natCast_nonneg %s) (Int.natCast_nonneg %s)\n",
					hU2, uVar, uVar, uVar, uVar)
				fmt.Fprintf(&sb, "  have %s : (0 : Int) ≤ (%s : Int) * (%s : Int) := Int.mul_nonneg (Int.natCast_nonneg %s) (Int.natCast_nonneg %s)\n",
					hUT, uVar, tVar, uVar, tVar)
				// w*(S + u)^2 - k*(C + delta*w*(S + u)) = Q(t) + w*u^2 + 2*w*cE*u*t + w*(2*s0 - delta*k)*u
				cUT := new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(wBig, cE))
				cU := new(big.Int).Mul(wBig, twoS0MinusDK)
				fmt.Fprintf(&sb, "  have %s : %s(%s * %s) - (%s : Int) * %s = (%s : Int) * ((%s : Int) * (%s : Int)) + (%s : Int) * (%s : Int) + (%s : Int) + (%s : Int) * ((%s : Int) * (%s : Int)) + (%s : Int) * ((%s : Int) * (%s : Int)) + (%s : Int) * (%s : Int) := by grind\n",
					hQuad, wPrefix, sumDInt, sumDInt, kBig.String(), quadRHSInt,
					q2.String(), tVar, tVar, q1.String(), tVar, q0.String(),
					wBig.String(), uVar, uVar, cUT.String(), uVar, tVar, cU.String(), uVar)
				sb.WriteString("  omega")
			}
			return sb.String(), true
		}
	}
	return "", false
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

	// Equality substitution + linear-target inequality chaining (both Nat and Int,
	// e.g. `n = a + b → e ≤ a * b → 4 * e ≤ n * n`).
	if bp, isImp := body.(binProp); isImp && bp.op == tokArrow {
		if proof, ok := synthPolyEqChainInequality(order, body, isInt, baseUsed); ok {
			return proof, true
		}
	}

	// Signed Int path: unguarded identities/SOS AND guarded Int hypothesis peeling.
	if isInt {
		usedInt := make(map[string]bool, len(baseUsed)+8)
		for k, v := range baseUsed {
			usedInt[k] = v
		}
		topHypNames, rcasesLines, hyps, cmp, allCmp, ok := peelAllCmpHyps(body, usedInt)
		if !ok {
			return "", false
		}
		pL, okL := arithToRatPoly(cmp.left, order)
		pR, okR := arithToRatPoly(cmp.right, order)
		if !okL || !okR {
			return "", false
		}
		if cmp.op == tokEq {
			if len(topHypNames) > 0 {
				return "", false
			}
			if len(pR.sub(pL).terms) != 0 {
				return "", false
			}
			if pL.totalDegree() < 2 && pR.totalDegree() < 2 {
				return "", false
			}
			return fmt.Sprintf("intro %s\ngrind", strings.Join(order, " ")), true
		}
		loNode, hiNode, okNorm := normalizeCmpToLe(cmp, true)
		if !okNorm {
			return "", false
		}
		pLo, okLo := arithToRatPoly(loNode, order)
		pHi, okHi := arithToRatPoly(hiNode, order)
		if !okLo || !okHi {
			return "", false
		}
		if pLo.totalDegree() < 2 && pHi.totalDegree() < 2 {
			return "", false
		}
		if len(topHypNames) == 0 {
			return synthPolyInequalityCore(order, loNode, hiNode, pLo, pHi, true)
		}

		diff := pHi.sub(pLo)

		// Guarded Int Path 1: If diff is ALREADY globally SOS (or rational multiplier-SOS)
		// over Int, emit the direct global certificate!
		if deg := diff.totalDegree(); deg >= 2 && deg <= 6 && deg%2 == 0 {
			if globalProof, okSOS := synthSOSLeanProof(order, loNode, hiNode, diff, true); okSOS {
				idMap := make(map[string]string, len(order))
				for _, v := range order {
					idMap[v] = v
				}
				loStr := renderQuotArith(loNode, idMap, true)
				hiStr := renderQuotArith(hiNode, idMap, true)
				hGlob := freshLocalName("_hglob", usedInt)
				var sb strings.Builder
				fmt.Fprintf(&sb, "have %s : ∀ %s : Int, (%s) ≤ (%s) := by\n", hGlob, strings.Join(order, " "), loStr, hiStr)
				sb.WriteString(indentBlock(globalProof, "  "))
				sb.WriteByte('\n')
				fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
				fmt.Fprintf(&sb, "have _hg := %s %s\n", hGlob, strings.Join(order, " "))
				sb.WriteString("omega")
				return sb.String(), true
			}
		}

		// Guarded Int Path 2: Linear equality / hyperplane substitution (e.g. `u + v + w = 0` -> `w = -(u + v)`).
		if proof, okEq := synthIntEqHyperplaneSub(order, topHypNames, rcasesLines, hyps, loNode, hiNode, usedInt); okEq {
			return proof, true
		}

		// Guarded Int Path 3: Peel Int lower bounds (`v ≥ 0`, `v > 0`, `v ≥ c`,
		// transitive `u ≤ v`) and lift into Nat Direct-Cone / Gap-Cone / Cyclic-Cone / SOS!
		if allCmp {
			if proof, okLift := synthIntLiftToNat(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, usedInt); okLift {
				return proof, true
			}
			// Guarded Int Path 4: Full linear cone basis inversion (`g_j = A_j x + b_j ≥ 0`
			// with rank == n -> substitute `D * x = M (g - b)` into Nat cone/Gap-Cone/SOS!).
			if proof, okCone := synthIntLinearConeSub(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, usedInt); okCone {
				return proof, true
			}
			// Guarded Int Path 5: Quadratic-constraint Lorentz / Aczél reverse Cauchy-Schwarz
			// and S-procedure multiplier certificates (`diff = SOS + ∑ λ_i g_i`).
			if proof, okQC := synthIntQuadConstraintCone(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, usedInt); okQC {
				return proof, true
			}
			// Guarded Int Path 6: Shift-invariant difference-chain substitution (`x_{i+1} - x_i ≥ c_i`).
			if proof, okSC := synthIntShiftChainSub(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, usedInt); okSC {
				return proof, true
			}
			// Guarded Int Path 7: Recursive factorable n-variable power-mean AM-GM (`∑ x_i^n ≥ n ∏ x_i`).
			if proof, okAM := synthPowerMeanAMGM(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, true, usedInt); okAM {
				return proof, true
			}
		}
		return "", false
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
	if deg >= 2 && deg <= 6 && deg%2 == 0 && len(order) <= 8 {
		if proof, ok := synthSOSLeanProof(order, loNode, hiNode, diff, isInt); ok {
			return proof, true
		}
		if proof, ok := synthSignedFourTermAMGMIntProof(order, loNode, hiNode, diff, isInt); ok {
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
	if len(terms) == 0 || len(terms) > 18 {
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
		// Divide out integer content of qInt to keep coefficients & denominators minimal.
		var qContent *big.Int
		for _, qc := range qInt.terms {
			absNum := new(big.Int).Abs(qc.Num())
			if qContent == nil {
				qContent = absNum
			} else {
				qContent = new(big.Int).GCD(nil, nil, qContent, absNum)
			}
		}
		if qContent != nil && qContent.Cmp(big.NewInt(1)) > 0 {
			invC := new(big.Rat).SetFrac(big.NewInt(1), qContent)
			for k, qc := range qInt.terms {
				qInt.terms[k] = new(big.Rat).Mul(qc, invC)
			}
			// Adjusted weight multiplies by qContent^2.
			c = new(big.Rat).Mul(c, new(big.Rat).SetInt(new(big.Int).Mul(qContent, qContent)))
		}
		// Adjusted weight w = c / dq^2 so w * qInt^2 == c * q^2.
		dq2 := new(big.Rat).SetInt(new(big.Int).Mul(dq, dq))
		w := new(big.Rat).Quo(c, dq2)
		globalDenom = bigLCM(globalDenom, w.Denom())
		prepped = append(prepped, prep{w: w, q: qInt})
	}

	if globalDenom.BitLen() > 64 {
		return nil, nil, false
	}

	scaleRat := new(big.Rat).SetInt(globalDenom)
	out := make([]intSOSTerm, 0, len(prepped))
	overallGCD := new(big.Int).Set(globalDenom)
	for _, pr := range prepped {
		wScaled := new(big.Rat).Mul(pr.w, scaleRat)
		if !wScaled.IsInt() || wScaled.Sign() <= 0 {
			return nil, nil, false
		}
		wn := new(big.Int).Set(wScaled.Num())
		overallGCD = new(big.Int).GCD(nil, nil, overallGCD, wn)
		out = append(out, intSOSTerm{
			weight: wn,
			poly:   pr.q,
		})
	}
	if overallGCD.Cmp(big.NewInt(1)) > 0 {
		globalDenom.Quo(globalDenom, overallGCD)
		for i := range out {
			out[i].weight.Quo(out[i].weight, overallGCD)
		}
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
	// Exact homogeneous / Newton-polytope basis + symmetry-orbit SDP + exact rational rounding
	// (handles 4-var quartic AM-GM where a^2b^2 has coeff 0, Cirtoaje cyclic quartic, etc.).
	if len(sosTerms) == 0 {
		if npBasis, okNP := buildNewtonPolytopeBasis(diff, 18); okNP && len(npBasis) > 0 {
			if terms, ok := synthSparseComponentSOS(diff, npBasis); ok && len(terms) > 0 {
				sosTerms = terms
			} else {
				constraints := buildGramConstraints(npBasis)
				freePairs := collectFreePairs(constraints)
				if terms, ok := trySynthesizeForBound(diff, big.NewRat(0, 1), npBasis, constraints, freePairs); ok && len(terms) > 0 {
					sosTerms = terms
				}
			}
		}
	}
	if len(sosTerms) == 0 && len(order) <= 4 {
		res := SynthesizeSOS(diff.format(), "0", order)
		if res.found && len(res.terms) > 0 {
			sosTerms = res.terms
		}
	}
	if len(sosTerms) == 0 {
		return synthMultiplierSOSLeanProof(order, loNode, hiNode, diff, isInt)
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
	var termProofs []string
	for i, qExpr := range qExprs {
		sName := freshLocalName(fmt.Sprintf("_s%d", i), used)
		fmt.Fprintf(&sb, "have %s := %s (%s)\n", sName, hsqName, qExpr)
		if cleared[i].weight.Cmp(big.NewInt(1)) == 0 {
			termProofs = append(termProofs, sName)
		} else {
			wName := freshLocalName(fmt.Sprintf("_w%d", i), used)
			fmt.Fprintf(&sb, "have %s := Int.mul_nonneg (by decide : (0 : Int) ≤ %s) %s\n", wName, cleared[i].weight.String(), sName)
			termProofs = append(termProofs, wName)
		}
	}
	accName := termProofs[0]
	for i := 1; i < len(termProofs); i++ {
		nextName := freshLocalName(fmt.Sprintf("_acc%d", i), used)
		fmt.Fprintf(&sb, "have %s := Int.add_nonneg %s %s\n", nextName, accName, termProofs[i])
		accName = nextName
	}
	hprodName := freshLocalName("_hprodnn", used)
	hdnnName := freshLocalName("_hdnn", used)
	fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s := %s.symm ▸ %s\n", hprodName, lhsScaled, hidName, accName)
	if scale.Cmp(big.NewInt(1)) == 0 {
		fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s - %s := %s\n", hdnnName, hiInt, loInt, hprodName)
	} else {
		hnegName := freshLocalName("_hneg", used)
		fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s - %s := by\n", hdnnName, hiInt, loInt)
		fmt.Fprintf(&sb, "  by_cases %s : %s - %s < 0\n", hnegName, hiInt, loInt)
		fmt.Fprintf(&sb, "  · have _hbad := Int.mul_neg_of_pos_of_neg (by decide : (0 : Int) < %s) %s\n", scale.String(), hnegName)
		sb.WriteString("    omega\n")
		sb.WriteString("  · omega\n")
	}
	if isInt {
		fmt.Fprintf(&sb, "exact Int.le_of_sub_nonneg %s", hdnnName)
	} else {
		fmt.Fprintf(&sb, "have %s : %s ≤ %s := Int.le_of_sub_nonneg %s\n", hcastName, loInt, hiInt, hdnnName)
		fmt.Fprintf(&sb, "exact Int.ofNat_le.mp %s", hcastName)
	}
	return sb.String(), true
}

// ============================================================================
// Engine 5B: Artin / Reznick Multiplier-SOS Lean 4 Emission
// ============================================================================

func synthMultiplierSOSLeanProof(order []string, loNode, hiNode arithNode, diff *ratPoly, isInt bool) (string, bool) {
	deg := diff.totalDegree()
	if len(order) == 0 || len(order) > 4 || deg < 2 || deg > 6 || deg%2 != 0 {
		return "", false
	}
	mult, hasConst, sqVarIdx, sosTerms, ok := synthesizeMultiplierSOS(diff)
	if !ok || mult == nil || len(sosTerms) == 0 {
		return "", false
	}
	lifted := mult.mul(diff)
	scale, cleared, okC := clearSOSTermDenominators(sosTerms, order)
	if !okC || !verifyClearedSOSIdentity(lifted, scale, cleared) {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	castMap := make(map[string]string, len(order))
	used := make(map[string]bool, len(order)+len(cleared)+16)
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

	var mParts []string
	if hasConst {
		mParts = append(mParts, "(1 : Int)")
	}
	for _, idx := range sqVarIdx {
		vx := castMap[order[idx]]
		mParts = append(mParts, fmt.Sprintf("(%s * %s)", vx, vx))
	}
	mExpr := strings.Join(mParts, " + ")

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

	lhsScaled := fmt.Sprintf("((%s) * (%s - %s))", mExpr, hiInt, loInt)
	if scale.Cmp(big.NewInt(1)) != 0 {
		lhsScaled = fmt.Sprintf("(%s * ((%s) * (%s - %s)))", scale.String(), mExpr, hiInt, loInt)
	}

	hsqName := freshLocalName("_hsq", used)
	hmName := freshLocalName("_hm", used)
	hmNN := freshLocalName("_hmnn", used)
	hnm := freshLocalName("_hnm", used)
	hidName := freshLocalName("_hid", used)
	hprodNN := freshLocalName("_hprodnn", used)
	hdNN := freshLocalName("_hdnn", used)
	hcastName := freshLocalName("_hcast", used)

	emitPosBranch := func(ind, hPos string) string {
		var b strings.Builder
		fmt.Fprintf(&b, "%shave %s : %s = %s := by grind only\n", ind, hidName, lhsScaled, strings.Join(sumParts, " + "))
		for i, qExpr := range qExprs {
			sName := freshLocalName(fmt.Sprintf("_s%d", i), used)
			fmt.Fprintf(&b, "%shave %s := %s (%s)\n", ind, sName, hsqName, qExpr)
		}
		fmt.Fprintf(&b, "%shave %s : (0 : Int) ≤ (%s) * (%s - %s) := by omega\n", ind, hprodNN, mExpr, hiInt, loInt)
		fmt.Fprintf(&b, "%shave %s : (0 : Int) ≤ (%s - %s) := %s _ _ %s %s\n", ind, hdNN, hiInt, loInt, hnm, hPos, hprodNN)
		if isInt {
			fmt.Fprintf(&b, "%somega", ind)
		} else {
			fmt.Fprintf(&b, "%shave %s : %s ≤ %s := by omega\n", ind, hcastName, loInt, hiInt)
			fmt.Fprintf(&b, "%sexact Int.ofNat_le.mp %s", ind, hcastName)
		}
		return b.String()
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	fmt.Fprintf(&sb, "have %s : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n", hsqName)
	sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
	sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
	fmt.Fprintf(&sb, "have %s : ∀ _a _b : Int, (0 : Int) < _a → (0 : Int) ≤ _a * _b → (0 : Int) ≤ _b := fun _a _b _ha _hab => by\n", hnm)
	sb.WriteString("  by_cases _hb : _b < 0\n")
	sb.WriteString("  · have _hneg : _a * _b < 0 := Int.mul_neg_of_pos_of_neg _ha _hb\n")
	sb.WriteString("    omega\n")
	sb.WriteString("  · omega\n")
	fmt.Fprintf(&sb, "let %s : Int := %s\n", hmName, mExpr)
	for _, idx := range sqVarIdx {
		vx := castMap[order[idx]]
		ms := freshLocalName(fmt.Sprintf("_ms%d", idx), used)
		fmt.Fprintf(&sb, "have %s := %s (%s)\n", ms, hsqName, vx)
	}
	if hasConst {
		hmPos := freshLocalName("_hmpos", used)
		fmt.Fprintf(&sb, "have %s : (0 : Int) < %s := by dsimp [%s]; omega\n", hmPos, hmName, hmName)
		sb.WriteString(emitPosBranch("", fmt.Sprintf("(by dsimp [%s] at %s; exact %s)", hmName, hmPos, hmPos)))
		return sb.String(), true
	}

	fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", hmNN, hmName, hmName)
	hm0 := freshLocalName("_hm0", used)
	hmPos := freshLocalName("_hmpos", used)
	fmt.Fprintf(&sb, "by_cases %s : %s = 0\n", hm0, hmName)
	// Zero branch: every x_i in sqVarIdx equals 0.
	sb.WriteString("· ")
	var zRWs []string
	for k, idx := range sqVarIdx {
		vx := castMap[order[idx]]
		zsq := freshLocalName(fmt.Sprintf("_hzs%d", k), used)
		zv := freshLocalName(fmt.Sprintf("_hz%d", k), used)
		if k > 0 {
			sb.WriteString("  ")
		}
		fmt.Fprintf(&sb, "have %s : (%s) * (%s) = 0 := by dsimp [%s] at %s; omega\n", zsq, vx, vx, hmName, hm0)
		fmt.Fprintf(&sb, "  have %s : %s = 0 := (Int.mul_eq_zero.mp %s).elim id id\n", zv, vx, zsq)
		zRWs = append(zRWs, zv)
	}
	// Compute face restriction polynomial (which synthesizeMultiplierSOS proved is all-nonneg even-power).
	inS := make(map[int]bool, len(sqVarIdx))
	for _, idx := range sqVarIdx {
		inS[idx] = true
	}
	subs := make([]*ratPoly, len(order))
	for i := range order {
		if inS[i] {
			subs[i] = newRatPoly(order)
		} else {
			p := newRatPoly(order)
			e := make([]int, len(order))
			e[i] = 1
			p.setExp(e, big.NewRat(1, 1))
			subs[i] = p
		}
	}
	face := substituteRatPoly(diff, order, subs)
	if len(face.terms) == 0 {
		hface := freshLocalName("_hface", used)
		fmt.Fprintf(&sb, "  have %s : %s - %s = 0 := by rw [%s]; grind only\n", hface, hiInt, loInt, strings.Join(zRWs, ", "))
		if isInt {
			sb.WriteString("  omega\n")
		} else {
			fmt.Fprintf(&sb, "  have %s : %s ≤ %s := by omega\n", hcastName, loInt, hiInt)
			fmt.Fprintf(&sb, "  exact Int.ofNat_le.mp %s\n", hcastName)
		}
	} else {
		// Emit nonneg proof for each surviving even-power term.
		var fParts []string
		var fProofs []string
		for _, k := range sortedMonoKeys(face) {
			c := face.terms[k]
			exps := parseMonoKey(k, len(order))
			termE := fmt.Sprintf("(%s : Int)", c.Num().String())
			termP := fmt.Sprintf("(by decide : (0 : Int) ≤ %s)", c.Num().String())
			for i, ex := range exps {
				vx := castMap[order[i]]
				for j := 0; j < ex/2; j++ {
					sqE := fmt.Sprintf("((%s) * (%s))", vx, vx)
					sqP := fmt.Sprintf("(%s (%s))", hsqName, vx)
					termE = fmt.Sprintf("(%s * %s)", termE, sqE)
					termP = fmt.Sprintf("(Int.mul_nonneg %s %s)", termP, sqP)
				}
			}
			fParts = append(fParts, termE)
			fProofs = append(fProofs, termP)
		}
		faceSumE := strings.Join(fParts, " + ")
		faceSumP := fProofs[0]
		for _, fp := range fProofs[1:] {
			faceSumP = fmt.Sprintf("(Int.add_nonneg %s %s)", faceSumP, fp)
		}
		hface := freshLocalName("_hface", used)
		fmt.Fprintf(&sb, "  have %s : %s - %s = %s := by rw [%s]; grind only\n", hface, hiInt, loInt, faceSumE, strings.Join(zRWs, ", "))
		hfnn := freshLocalName("_hfnn", used)
		fmt.Fprintf(&sb, "  have %s : (0 : Int) ≤ %s - %s := %s.symm ▸ %s\n", hfnn, hiInt, loInt, hface, faceSumP)
		if isInt {
			sb.WriteString("  omega\n")
		} else {
			fmt.Fprintf(&sb, "  have %s : %s ≤ %s := by omega\n", hcastName, loInt, hiInt)
			fmt.Fprintf(&sb, "  exact Int.ofNat_le.mp %s\n", hcastName)
		}
	}
	// Positive branch.
	sb.WriteString("· ")
	fmt.Fprintf(&sb, "have %s : (0 : Int) < %s := by omega\n", hmPos, hmName)
	posBody := emitPosBranch("  ", fmt.Sprintf("(by dsimp [%s] at %s; exact %s)", hmName, hmPos, hmPos))
	sb.WriteString(posBody)
	return sb.String(), true
}

// ============================================================================
// Engine 5C: Linear Equality / Hyperplane Substitution over `Int`
// ============================================================================

func ratPolyToIntArithNode(p *ratPoly) arithNode {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return intLit{val: big.NewInt(0)}
	}
	nv := len(p.vars)
	var acc arithNode
	for idx, k := range keys {
		c := p.terms[k]
		num := new(big.Int).Set(c.Num())
		neg := num.Sign() < 0
		absNum := new(big.Int).Abs(num)
		exps := parseMonoKey(k, nv)
		var term arithNode
		for i, e := range exps {
			for j := 0; j < e; j++ {
				vr := varRef{name: p.vars[i]}
				if term == nil {
					term = vr
				} else {
					term = binArith{op: tokStar, left: term, right: vr, signed: true}
				}
			}
		}
		if term == nil {
			term = intLit{val: absNum}
		} else if absNum.Cmp(big.NewInt(1)) != 0 {
			term = binArith{op: tokStar, left: intLit{val: absNum}, right: term, signed: true}
		}
		if idx == 0 {
			if neg {
				acc = negArith{sub: term}
			} else {
				acc = term
			}
		} else {
			if neg {
				acc = binArith{op: tokMinus, left: acc, right: term, signed: true}
			} else {
				acc = binArith{op: tokPlus, left: acc, right: term, signed: true}
			}
		}
	}
	return acc
}

func synthIntEqHyperplaneSub(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, used map[string]bool) (string, bool) {
	if len(order) < 2 {
		return "", false
	}
	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}

	for hiIdx, h := range hyps {
		if h.cmp.op != tokEq {
			continue
		}
		pL, okL := arithToRatPoly(h.cmp.left, order)
		pR, okR := arithToRatPoly(h.cmp.right, order)
		if !okL || !okR {
			continue
		}
		eqPoly := pL.sub(pR)
		if eqPoly.totalDegree() != 1 {
			continue
		}

		// Find any variable v with unit integer coefficient ±1.
		for vi, v := range order {
			coeff, okC := extractPureLinearVarCoeff(eqPoly, v)
			if !okC || coeff == nil {
				continue
			}
			absC := new(big.Int).Abs(coeff)
			if absC.Cmp(big.NewInt(1)) != 0 {
				continue
			}
			// eqPoly = coeff * v + rest = 0 => v = -rest / coeff.
			vPoly := newRatPoly(order)
			e := make([]int, len(order))
			e[vi] = 1
			vPoly.setExp(e, big.NewRat(1, 1))
			rest := eqPoly.sub(vPoly.mul(newRatPolyConst(order, new(big.Rat).SetInt(coeff))))
			subRat := rest.mul(newRatPolyConst(order, new(big.Rat).SetInt(new(big.Int).Neg(coeff))))

			// Remaining variables (order without v).
			remVars := make([]string, 0, len(order)-1)
			for j, u := range order {
				if j != vi {
					remVars = append(remVars, u)
				}
			}
			subRed, okRest := restrictRatPoly(subRat, remVars)
			if !okRest {
				continue
			}
			// Ensure all coefficients are integers.
			allInt := true
			for _, c := range subRed.terms {
				if !c.IsInt() {
					allInt = false
					break
				}
			}
			if !allInt {
				continue
			}

			subNode := ratPolyToIntArithNode(subRed)
			subExpr := renderQuotArith(subNode, idMap, true)
			subLo := substSingleVar(loNode, v, subNode)
			subHi := substSingleVar(hiNode, v, subNode)

			remIdMap := make(map[string]string, len(remVars))
			for _, u := range remVars {
				remIdMap[u] = u
			}
			subLoStr := renderQuotArith(subLo, remIdMap, true)
			subHiStr := renderQuotArith(subHi, remIdMap, true)

			// Substitute v into remaining hypotheses.
			var remHypStrs []string
			var remHypOrigIdx []int
			for hj, oh := range hyps {
				if hj == hiIdx {
					continue
				}
				ol := substSingleVar(oh.cmp.left, v, subNode)
				or := substSingleVar(oh.cmp.right, v, subNode)
				opStr := ""
				switch oh.cmp.op {
				case tokEq:
					opStr = "="
				case tokLe:
					opStr = "≤"
				case tokGe:
					opStr = "≥"
				case tokLt:
					opStr = "<"
				case tokGt:
					opStr = ">"
				default:
					opStr = ""
				}
				if opStr == "" {
					remHypStrs = nil
					break
				}
				remHypStrs = append(remHypStrs, fmt.Sprintf("(%s) %s (%s)", renderQuotArith(ol, remIdMap, true), opStr, renderQuotArith(or, remIdMap, true)))
				remHypOrigIdx = append(remHypOrigIdx, hj)
			}
			if len(remHypStrs) != len(hyps)-1 {
				continue
			}

			// Build reduced Int theorem statement and recursively prove it!
			var redStmt strings.Builder
			fmt.Fprintf(&redStmt, "∀ (%s : Int), ", strings.Join(remVars, " "))
			for _, hs := range remHypStrs {
				fmt.Fprintf(&redStmt, "%s → ", hs)
			}
			fmt.Fprintf(&redStmt, "(%s) ≤ (%s)", subLoStr, subHiStr)

			innerProof, okIn := synthPolyEqualityOrInequality(redStmt.String())
			if !okIn {
				continue
			}

			hRed := freshLocalName("_hred", used)
			hSub := freshLocalName("_hsub", used)
			hLoEq := freshLocalName("_hloeq", used)
			hHiEq := freshLocalName("_hhieq", used)
			hRes := freshLocalName("_hres", used)
			loStr := renderQuotArith(loNode, idMap, true)
			hiStr := renderQuotArith(hiNode, idMap, true)

			var sb strings.Builder
			fmt.Fprintf(&sb, "have %s : %s := by\n", hRed, redStmt.String())
			sb.WriteString(indentBlock(innerProof, "  "))
			sb.WriteByte('\n')
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}
			fmt.Fprintf(&sb, "have %s : %s = %s := by omega\n", hSub, v, subExpr)
			var argProofs []string
			for k, hj := range remHypOrigIdx {
				hp := freshLocalName(fmt.Sprintf("_hrh%d", k), used)
				fmt.Fprintf(&sb, "have %s : %s := by rw [%s] at %s; grind only\n", hp, remHypStrs[k], hSub, hyps[hj].hypName)
				argProofs = append(argProofs, hp)
			}
			if len(argProofs) > 0 {
				fmt.Fprintf(&sb, "have %s := %s %s %s\n", hRes, hRed, strings.Join(remVars, " "), strings.Join(argProofs, " "))
			} else {
				fmt.Fprintf(&sb, "have %s := %s %s\n", hRes, hRed, strings.Join(remVars, " "))
			}
			fmt.Fprintf(&sb, "have %s : %s = %s := by rw [%s]; try grind only\n", hLoEq, loStr, subLoStr, hSub)
			fmt.Fprintf(&sb, "have %s : %s = %s := by rw [%s]; try grind only\n", hHiEq, hiStr, subHiStr, hSub)
			sb.WriteString("omega")
			return sb.String(), true
		}
	}
	return "", false
}

// ============================================================================
// Engine 5D: Full Linear Cone Coordinate Substitution over `Int`
// ============================================================================

func invertRatMatrix(A [][]*big.Rat) ([][]*big.Rat, bool) {
	n := len(A)
	M := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).Set(A[i][j])
			if i == j {
				M[i][n+j] = big.NewRat(1, 1)
			} else {
				M[i][n+j] = new(big.Rat)
			}
		}
	}
	for c := 0; c < n; c++ {
		piv := -1
		for r := c; r < n; r++ {
			if M[r][c].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv == -1 {
			return nil, false
		}
		M[c], M[piv] = M[piv], M[c]
		inv := new(big.Rat).Inv(M[c][c])
		for j := c; j < 2*n; j++ {
			if M[c][j].Sign() != 0 {
				M[c][j].Mul(M[c][j], inv)
			}
		}
		for r := 0; r < n; r++ {
			if r == c || M[r][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(M[r][c])
			for j := c; j < 2*n; j++ {
				if M[c][j].Sign() != 0 {
					M[r][j].Sub(M[r][j], new(big.Rat).Mul(f, M[c][j]))
				}
			}
		}
	}
	invM := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		invM[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			invM[i][j] = M[i][n+j]
		}
	}
	return invM, true
}

func synthIntLinearConeSub(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, used map[string]bool) (string, bool) {
	n := len(order)
	if n < 2 || n > 5 || len(hyps) < n || diff.totalDegree() < 2 || diff.totalDegree() > 6 {
		return "", false
	}
	type linHyp struct {
		poly    *ratPoly // g(x) >= 0
		row     []*big.Rat
		bVal    *big.Rat // g(x) = sum row[i]*x_i + bVal
		rawExpr string
		hypName string
	}
	idMap := make(map[string]string, n)
	for _, v := range order {
		idMap[v] = v
	}
	var cands []linHyp
	for _, h := range hyps {
		if h.cmp.op == tokEq {
			continue
		}
		loH, hiH, okN := normalizeCmpToLe(h.cmp, true)
		if !okN {
			continue
		}
		pLoH, ok1 := arithToRatPoly(loH, order)
		pHiH, ok2 := arithToRatPoly(hiH, order)
		if !ok1 || !ok2 {
			continue
		}
		g := pHiH.sub(pLoH)
		if g.totalDegree() != 1 {
			continue
		}
		row := make([]*big.Rat, n)
		for i := 0; i < n; i++ {
			e := make([]int, n)
			e[i] = 1
			if c, ok := g.terms[monoKey(e)]; ok {
				row[i] = new(big.Rat).Set(c)
			} else {
				row[i] = new(big.Rat)
			}
		}
		bVal := new(big.Rat)
		if c, ok := g.terms[monoKey(make([]int, n))]; ok {
			bVal.Set(c)
		}
		rawExpr := fmt.Sprintf("(%s) - (%s)", renderQuotArith(hiH, idMap, true), renderQuotArith(loH, idMap, true))
		cands = append(cands, linHyp{poly: g, row: row, bVal: bVal, rawExpr: rawExpr, hypName: h.hypName})
	}
	if len(cands) < n {
		return "", false
	}

	// Prefer homogeneous linear inequalities (bVal == 0) first.
	sort.SliceStable(cands, func(i, j int) bool {
		iz := cands[i].bVal.Sign() == 0
		jz := cands[j].bVal.Sign() == 0
		return iz && !jz
	})

	// Enumerate up to 16 n-element combinations of linear hypotheses.
	tried := 0
	var chosen []int
	var foundProof string
	var foundOK bool
	var dfs func(start, depth int)
	dfs = func(start, depth int) {
		if foundOK || tried >= 16 {
			return
		}
		if depth == n {
			tried++
			A := make([][]*big.Rat, n)
			for i, idx := range chosen {
				A[i] = cands[idx].row
			}
			invA, okInv := invertRatMatrix(A)
			if !okInv {
				return
			}
			// x = invA * (g - b).
			gVars := make([]string, n)
			for j := 0; j < n; j++ {
				gVars[j] = freshLocalName(fmt.Sprintf("_g%d", j), used)
			}
			subs := make([]*ratPoly, n)
			for i := 0; i < n; i++ {
				si := newRatPoly(gVars)
				cConst := new(big.Rat)
				for j := 0; j < n; j++ {
					if invA[i][j].Sign() != 0 {
						e := make([]int, n)
						e[j] = 1
						si.setExp(e, new(big.Rat).Set(invA[i][j]))
						cConst.Sub(cConst, new(big.Rat).Mul(invA[i][j], cands[chosen[j]].bVal))
					}
				}
				if cConst.Sign() != 0 {
					si.setExp(make([]int, n), cConst)
				}
				subs[i] = si
			}
			qRat := substituteRatPoly(diff, gVars, subs)
			if len(qRat.terms) == 0 {
				return
			}
			// Clear scalar denominators of qRat to obtain integer polynomial scale * diff = qInt.
			denomLCM := big.NewInt(1)
			for _, c := range qRat.terms {
				denomLCM = bigLCM(denomLCM, c.Denom())
			}
			if denomLCM.BitLen() > 32 {
				return
			}
			scaleRat := new(big.Rat).SetInt(denomLCM)
			qInt := newRatPoly(gVars)
			overallGCD := new(big.Int).Set(denomLCM)
			for k, c := range qRat.terms {
				sc := new(big.Rat).Mul(c, scaleRat)
				if !sc.IsInt() {
					return
				}
				qInt.terms[k] = sc
				overallGCD = new(big.Int).GCD(nil, nil, overallGCD, new(big.Int).Abs(sc.Num()))
			}
			scale := new(big.Int).Quo(denomLCM, overallGCD)
			if overallGCD.Cmp(big.NewInt(1)) > 0 {
				invG := new(big.Rat).SetFrac(big.NewInt(1), overallGCD)
				for k, c := range qInt.terms {
					qInt.terms[k] = new(big.Rat).Mul(c, invG)
				}
			}

			qPos, qNeg, okSp := splitIntRatPoly(qInt)
			if !okSp {
				return
			}
			qLoNode := ratPolyToNatArithNode(qNeg)
			qHiNode := ratPolyToNatArithNode(qPos)
			innerProof, okIn := synthPolyInequalityCore(gVars, qLoNode, qHiNode, qNeg, qPos, false)
			if !okIn {
				return
			}

			gIdMap := make(map[string]string, n)
			gCastMap := make(map[string]string, n)
			gNatNames := make([]string, n)
			for j := 0; j < n; j++ {
				gIdMap[gVars[j]] = gVars[j]
				gn := freshLocalName(fmt.Sprintf("_gn%d", j), used)
				gNatNames[j] = gn
				gCastMap[gVars[j]] = fmt.Sprintf("(%s : Int)", gn)
			}
			qLoNatStr := renderQuotArith(qLoNode, gIdMap, false)
			qHiNatStr := renderQuotArith(qHiNode, gIdMap, false)
			qLoIntStr := renderQuotArith(qLoNode, gCastMap, true)
			qHiIntStr := renderQuotArith(qHiNode, gCastMap, true)
			loStr := renderQuotArith(loNode, idMap, true)
			hiStr := renderQuotArith(hiNode, idMap, true)

			hCone := freshLocalName("_hcone", used)
			hID := freshLocalName("_hid", used)
			hQN := freshLocalName("_hqn", used)
			hQI := freshLocalName("_hqi", used)
			var sb strings.Builder
			fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ≤ %s := by\n", hCone, strings.Join(gVars, " "), qLoNatStr, qHiNatStr)
			sb.WriteString(indentBlock(innerProof, "  "))
			sb.WriteByte('\n')
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}
			rwEqs := make([]string, n)
			for j := 0; j < n; j++ {
				ch := cands[chosen[j]]
				hnn := freshLocalName(fmt.Sprintf("_hgnn%d", j), used)
				heq := freshLocalName(fmt.Sprintf("_hgeq%d", j), used)
				rwEqs[j] = heq
				fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s := by omega\n", hnn, ch.rawExpr)
				fmt.Fprintf(&sb, "let %s : Nat := (%s).toNat\n", gNatNames[j], ch.rawExpr)
				fmt.Fprintf(&sb, "have %s : (%s : Int) = %s := Int.toNat_of_nonneg %s\n", heq, gNatNames[j], ch.rawExpr, hnn)
			}
			fmt.Fprintf(&sb, "have %s := %s %s\n", hQN, hCone, strings.Join(gNatNames, " "))
			fmt.Fprintf(&sb, "have %s : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr %s\n", hQI, renderQuotArith(qLoNode, map[string]string{}, false), renderQuotArith(qHiNode, map[string]string{}, false), hQN)
			// Rewrite directly with Int-rendered qLoIntStr / qHiIntStr (more robust across binder names).
			sb.Reset()
			fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ≤ %s := by\n", hCone, strings.Join(gVars, " "), qLoNatStr, qHiNatStr)
			sb.WriteString(indentBlock(innerProof, "  "))
			sb.WriteByte('\n')
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}
			for j := 0; j < n; j++ {
				ch := cands[chosen[j]]
				hnn := freshLocalName(fmt.Sprintf("_hgnn%d", j), used)
				heq := rwEqs[j]
				fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s := by omega\n", hnn, ch.rawExpr)
				fmt.Fprintf(&sb, "let %s : Nat := (%s).toNat\n", gNatNames[j], ch.rawExpr)
				fmt.Fprintf(&sb, "have %s : (%s : Int) = %s := Int.toNat_of_nonneg %s\n", heq, gNatNames[j], ch.rawExpr, hnn)
			}
			qNatLoInst := renderQuotArith(qLoNode, func() map[string]string {
				m := make(map[string]string, n)
				for j := 0; j < n; j++ {
					m[gVars[j]] = gNatNames[j]
				}
				return m
			}(), false)
			qNatHiInst := renderQuotArith(qHiNode, func() map[string]string {
				m := make(map[string]string, n)
				for j := 0; j < n; j++ {
					m[gVars[j]] = gNatNames[j]
				}
				return m
			}(), false)
			fmt.Fprintf(&sb, "have %s := %s %s\n", hQN, hCone, strings.Join(gNatNames, " "))
			fmt.Fprintf(&sb, "have %s : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr %s\n", hQI, qNatLoInst, qNatHiInst, hQN)
			diffLHS := fmt.Sprintf("((%s) - (%s))", hiStr, loStr)
			if scale.Cmp(big.NewInt(1)) != 0 {
				diffLHS = fmt.Sprintf("((%s : Int) * ((%s) - (%s)))", scale.String(), hiStr, loStr)
			}
			fmt.Fprintf(&sb, "have %s : %s = (%s) - (%s) := by rw [%s]; grind only\n", hID, diffLHS, qHiIntStr, qLoIntStr, strings.Join(rwEqs, ", "))
			if scale.Cmp(big.NewInt(1)) == 0 {
				sb.WriteString("have _hd : (0 : Int) ≤ (" + hiStr + ") - (" + loStr + ") := by grind\n")
				sb.WriteString("omega")
			} else {
				hnm := freshLocalName("_hnm", used)
				fmt.Fprintf(&sb, "have %s : ∀ _a _b : Int, (0 : Int) < _a → (0 : Int) ≤ _a * _b → (0 : Int) ≤ _b := fun _a _b _ha _hab => by\n", hnm)
				sb.WriteString("  by_cases _hb : _b < 0\n")
				sb.WriteString("  · have _hneg : _a * _b < 0 := Int.mul_neg_of_pos_of_neg _ha _hb\n")
				sb.WriteString("    omega\n")
				sb.WriteString("  · omega\n")
				fmt.Fprintf(&sb, "have _hp : (0 : Int) ≤ %s := by grind\n", diffLHS)
				fmt.Fprintf(&sb, "have _hd := %s (%s : Int) ((%s) - (%s)) (by decide) _hp\n", hnm, scale.String(), hiStr, loStr)
				sb.WriteString("omega")
			}
			foundProof = sb.String()
			foundOK = true
			return
		}
		for i := start; i <= len(cands)-(n-depth); i++ {
			chosen = append(chosen, i)
			dfs(i+1, depth+1)
			chosen = chosen[:len(chosen)-1]
			if foundOK {
				return
			}
		}
	}
	dfs(0, 0)
	return foundProof, foundOK
}

// ============================================================================
// Engine 5E: Quadratic-Constraint Lorentz/Aczél & S-Procedure Certificates
// ============================================================================

type lorentzHyp struct {
	hypName string
	gPoly   *ratPoly
	gExpr   string
	headVar int
	headC   *big.Int // > 0
	tailIdx []int
	tailC   []*big.Int // > 0 (coefficient of -v^2)
}

func bigIntExactSqrt(n *big.Int) (*big.Int, bool) {
	if n == nil || n.Sign() < 0 {
		return nil, false
	}
	r := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(r, r).Cmp(n) == 0 {
		return r, true
	}
	return nil, false
}

func parseLorentzConeHyp(h peeledCmpHyp, order []string, idMap map[string]string) (lorentzHyp, bool) {
	if h.cmp.op == tokEq {
		return lorentzHyp{}, false
	}
	loH, hiH, okN := normalizeCmpToLe(h.cmp, true)
	if !okN {
		return lorentzHyp{}, false
	}
	pLo, ok1 := arithToRatPoly(loH, order)
	pHi, ok2 := arithToRatPoly(hiH, order)
	if !ok1 || !ok2 {
		return lorentzHyp{}, false
	}
	g := pHi.sub(pLo)
	if g.totalDegree() != 2 || len(g.terms) < 2 {
		return lorentzHyp{}, false
	}
	nv := len(order)
	headVar := -1
	var headC *big.Int
	var tailIdx []int
	var tailC []*big.Int

	for _, k := range sortedMonoKeys(g) {
		c := g.terms[k]
		if !c.IsInt() || c.Sign() == 0 {
			return lorentzHyp{}, false
		}
		exps := parseMonoKey(k, nv)
		sqIdx := -1
		for i, e := range exps {
			if e == 2 && sqIdx == -1 {
				sqIdx = i
			} else if e != 0 {
				return lorentzHyp{}, false // must be pure diagonal squares
			}
		}
		if sqIdx < 0 {
			return lorentzHyp{}, false
		}
		if c.Sign() > 0 {
			if headVar != -1 {
				return lorentzHyp{}, false // require unique positive timelike term
			}
			headVar = sqIdx
			headC = new(big.Int).Set(c.Num())
		} else {
			tailIdx = append(tailIdx, sqIdx)
			tailC = append(tailC, new(big.Int).Neg(c.Num()))
		}
	}
	if headVar < 0 || len(tailIdx) == 0 {
		return lorentzHyp{}, false
	}
	gExpr := fmt.Sprintf("((%s) - (%s))", renderQuotArith(hiH, idMap, true), renderQuotArith(loH, idMap, true))
	return lorentzHyp{
		hypName: h.hypName,
		gPoly:   g,
		gExpr:   gExpr,
		headVar: headVar,
		headC:   headC,
		tailIdx: tailIdx,
		tailC:   tailC,
	}, true
}

func synthIntLorentzReverseCS(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, used map[string]bool) (string, bool) {
	if diff.totalDegree() != 4 || len(hyps) < 2 {
		return "", false
	}
	nv := len(order)
	idMap := make(map[string]string, nv)
	for _, v := range order {
		idMap[v] = v
	}
	var lhyps []lorentzHyp
	for _, h := range hyps {
		if lh, ok := parseLorentzConeHyp(h, order, idMap); ok {
			lhyps = append(lhyps, lh)
		}
	}
	if len(lhyps) < 2 {
		return "", false
	}

	makeVar := func(idx int) *ratPoly {
		p := newRatPoly(order)
		e := make([]int, nv)
		e[idx] = 1
		p.setExp(e, big.NewRat(1, 1))
		return p
	}
	makeSq := func(idx int, c *big.Int) *ratPoly {
		p := newRatPoly(order)
		e := make([]int, nv)
		e[idx] = 2
		p.setExp(e, new(big.Rat).SetInt(c))
		return p
	}

	for a := 0; a < len(lhyps); a++ {
		for b := a + 1; b < len(lhyps); b++ {
			h1, h2 := lhyps[a], lhyps[b]
			k := len(h1.tailIdx)
			if len(h2.tailIdx) != k {
				continue
			}
			// Require disjoint variable sets between the two Lorentz cones.
			seen := map[int]bool{h1.headVar: true}
			disjoint := true
			for _, idx := range h1.tailIdx {
				seen[idx] = true
			}
			if seen[h2.headVar] {
				disjoint = false
			}
			for _, idx := range h2.tailIdx {
				if seen[idx] {
					disjoint = false
				}
			}
			if !disjoint {
				continue
			}
			p0, ok0 := bigIntExactSqrt(new(big.Int).Mul(h1.headC, h2.headC))
			if !ok0 {
				continue
			}
			// Match tail variables in order (checking rational square weights p_i = sqrt(c_i * d_i)).
			pWeights := make([]*big.Int, k)
			signs := make([]int64, k)
			okW := true
			for i := 0; i < k; i++ {
				pi, okI := bigIntExactSqrt(new(big.Int).Mul(h1.tailC[i], h2.tailC[i]))
				if !okI {
					okW = false
					break
				}
				pWeights[i] = pi
				// Infer sign s_i ∈ {+1, -1} from coefficient of a0 * b0 * u_i * v_i in diff.
				e := make([]int, nv)
				e[h1.headVar]++
				e[h2.headVar]++
				e[h1.tailIdx[i]]++
				e[h2.tailIdx[i]]++
				tc := diff.terms[monoKey(e)]
				want := new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(p0, pi))
				if tc == nil || !tc.IsInt() {
					okW = false
					break
				}
				if tc.Num().Cmp(new(big.Int).Neg(want)) == 0 {
					signs[i] = 1
				} else if tc.Num().Cmp(want) == 0 {
					signs[i] = -1
				} else {
					okW = false
					break
				}
			}
			if !okW {
				continue
			}

			// Build U, V, dot, A, Z and verify exact algebraic identities.
			U := newRatPoly(order)
			V := newRatPoly(order)
			dot := newRatPoly(order)
			var uParts, vParts, dotParts []string
			for i := 0; i < k; i++ {
				U = U.add(makeSq(h1.tailIdx[i], h1.tailC[i]))
				V = V.add(makeSq(h2.tailIdx[i], h2.tailC[i]))
				u := order[h1.tailIdx[i]]
				v := order[h2.tailIdx[i]]
				if h1.tailC[i].Cmp(big.NewInt(1)) == 0 {
					uParts = append(uParts, fmt.Sprintf("(%s * %s)", u, u))
				} else {
					uParts = append(uParts, fmt.Sprintf("(%s * (%s * %s))", h1.tailC[i].String(), u, u))
				}
				if h2.tailC[i].Cmp(big.NewInt(1)) == 0 {
					vParts = append(vParts, fmt.Sprintf("(%s * %s)", v, v))
				} else {
					vParts = append(vParts, fmt.Sprintf("(%s * (%s * %s))", h2.tailC[i].String(), v, v))
				}
				coeff := new(big.Int).Mul(big.NewInt(signs[i]), pWeights[i])
				term := makeVar(h1.tailIdx[i]).mul(makeVar(h2.tailIdx[i])).mul(newRatPolyConst(order, new(big.Rat).SetInt(coeff)))
				dot = dot.add(term)
				if coeff.Cmp(big.NewInt(1)) == 0 {
					dotParts = append(dotParts, fmt.Sprintf("(%s * %s)", u, v))
				} else if coeff.Cmp(big.NewInt(-1)) == 0 {
					dotParts = append(dotParts, fmt.Sprintf("(-(%s * %s))", u, v))
				} else {
					dotParts = append(dotParts, fmt.Sprintf("((%s : Int) * (%s * %s))", coeff.String(), u, v))
				}
			}

			// Verify S = U * V - dot^2 decomposes via exact Lagrange squares.
			S := U.mul(V).sub(dot.mul(dot))
			lagCheck := newRatPoly(order)
			var lagParts []string
			var lagExprs []string
			lagOK := true
			for i := 0; i < k; i++ {
				for j := i + 1; j < k; j++ {
					t1, ok1 := bigIntExactSqrt(new(big.Int).Mul(h1.tailC[i], h2.tailC[j]))
					t2, ok2 := bigIntExactSqrt(new(big.Int).Mul(h1.tailC[j], h2.tailC[i]))
					if !ok1 || !ok2 {
						lagOK = false
						break
					}
					sgn := signs[i] * signs[j]
					q := makeVar(h1.tailIdx[i]).mul(makeVar(h2.tailIdx[j])).mul(newRatPolyConst(order, new(big.Rat).SetInt(t1)))
					r := makeVar(h1.tailIdx[j]).mul(makeVar(h2.tailIdx[i])).mul(newRatPolyConst(order, new(big.Rat).SetInt(new(big.Int).Mul(big.NewInt(sgn), t2))))
					diffQR := q.sub(r)
					lagCheck = lagCheck.add(diffQR.mul(diffQR))
					qe := formatIntRatPoly(diffQR, idMap)
					lagExprs = append(lagExprs, qe)
					lagParts = append(lagParts, fmt.Sprintf("((%s) * (%s))", qe, qe))
				}
				if !lagOK {
					break
				}
			}
			if !lagOK || len(S.sub(lagCheck).terms) != 0 {
				continue
			}

			p0a0b0 := makeVar(h1.headVar).mul(makeVar(h2.headVar)).mul(newRatPolyConst(order, new(big.Rat).SetInt(p0)))
			Z := h1.gPoly.mul(V).add(h2.gPoly.mul(U)).add(U.mul(V)).add(dot.mul(dot))
			twoABDot := p0a0b0.mul(dot).mul(newRatPolyConst(order, big.NewRat(2, 1)))
			if len(diff.sub(Z.sub(twoABDot)).terms) != 0 {
				continue
			}
			// Double-check the core algebraic identity for Z^2 - (2*p0*a0*b0*dot)^2.
			lhsSq := Z.mul(Z).sub(twoABDot.mul(twoABDot))
			tGV := h1.gPoly.mul(V).sub(h2.gPoly.mul(U))
			rhsSq := tGV.mul(tGV).add(S.mul(h1.gPoly.mul(h2.gPoly).mul(newRatPolyConst(order, big.NewRat(4, 1))).add(h1.gPoly.mul(V).mul(newRatPolyConst(order, big.NewRat(2, 1)))).add(h2.gPoly.mul(U).mul(newRatPolyConst(order, big.NewRat(2, 1)))).add(S)))
			if len(lhsSq.sub(rhsSq).terms) != 0 {
				continue
			}

			// Emit pure core Lean 4.37.1 proof!
			loStr := renderQuotArith(loNode, idMap, true)
			hiStr := renderQuotArith(hiNode, idMap, true)
			uExpr := strings.Join(uParts, " + ")
			vExpr := strings.Join(vParts, " + ")
			dotExpr := strings.Join(dotParts, " + ")
			a0v := order[h1.headVar]
			b0v := order[h2.headVar]
			abExpr := fmt.Sprintf("(%s * %s)", a0v, b0v)
			if p0.Cmp(big.NewInt(1)) != 0 {
				abExpr = fmt.Sprintf("((%s : Int) * (%s * %s))", p0.String(), a0v, b0v)
			}

			hsq := freshLocalName("_hsq", used)
			g1N := freshLocalName("_g1", used)
			g2N := freshLocalName("_g2", used)
			uN := freshLocalName("_U", used)
			vN := freshLocalName("_V", used)
			dN := freshLocalName("_dot", used)
			sN := freshLocalName("_S", used)
			zN := freshLocalName("_Z", used)
			xN := freshLocalName("_X", used)

			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
			for _, rc := range rcasesLines {
				sb.WriteString(rc)
				sb.WriteByte('\n')
			}
			fmt.Fprintf(&sb, "have %s : ∀ _t : Int, (0 : Int) ≤ _t * _t := fun _t => by\n", hsq)
			sb.WriteString("  rcases Int.le_total 0 _t with _h | _h\n")
			sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
			sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
			fmt.Fprintf(&sb, "let %s : Int := %s\n", g1N, h1.gExpr)
			fmt.Fprintf(&sb, "let %s : Int := %s\n", g2N, h2.gExpr)
			fmt.Fprintf(&sb, "have _hg1 : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", g1N, g1N)
			fmt.Fprintf(&sb, "have _hg2 : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", g2N, g2N)
			fmt.Fprintf(&sb, "let %s : Int := %s\n", uN, uExpr)
			fmt.Fprintf(&sb, "let %s : Int := %s\n", vN, vExpr)
			fmt.Fprintf(&sb, "let %s : Int := %s\n", dN, dotExpr)
			for _, idx := range h1.tailIdx {
				fmt.Fprintf(&sb, "have _hu_%d := %s %s\n", idx, hsq, order[idx])
			}
			for _, idx := range h2.tailIdx {
				fmt.Fprintf(&sb, "have _hv_%d := %s %s\n", idx, hsq, order[idx])
			}
			fmt.Fprintf(&sb, "have _hUnn : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", uN, uN)
			fmt.Fprintf(&sb, "have _hVnn : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", vN, vN)
			fmt.Fprintf(&sb, "let %s : Int := %s * %s - %s * %s\n", sN, uN, vN, dN, dN)
			if len(lagParts) == 0 {
				fmt.Fprintf(&sb, "have _hSnn : (0 : Int) ≤ %s := by dsimp [%s, %s, %s, %s]; grind only\n", sN, sN, uN, vN, dN)
			} else {
				fmt.Fprintf(&sb, "have _hSid : %s = %s := by dsimp [%s, %s, %s, %s]; grind only\n", sN, strings.Join(lagParts, " + "), sN, uN, vN, dN)
				for i, le := range lagExprs {
					fmt.Fprintf(&sb, "have _hl_%d := %s (%s)\n", i, hsq, le)
				}
				fmt.Fprintf(&sb, "have _hSnn : (0 : Int) ≤ %s := by omega\n", sN)
			}
			fmt.Fprintf(&sb, "let %s : Int := %s * %s + %s * %s + %s * %s + %s * %s\n", zN, g1N, vN, g2N, uN, uN, vN, dN, dN)
			fmt.Fprintf(&sb, "let %s : Int := 2 * %s * %s\n", xN, abExpr, dN)
			fmt.Fprintf(&sb, "have _hg1V := Int.mul_nonneg _hg1 _hVnn\n")
			fmt.Fprintf(&sb, "have _hg2U := Int.mul_nonneg _hg2 _hUnn\n")
			fmt.Fprintf(&sb, "have _hUV := Int.mul_nonneg _hUnn _hVnn\n")
			fmt.Fprintf(&sb, "have _hdsq := %s %s\n", hsq, dN)
			fmt.Fprintf(&sb, "have _hZnn : (0 : Int) ≤ %s := by dsimp [%s]; omega\n", zN, zN)
			fmt.Fprintf(&sb, "have _hdiff_id : (%s) - (%s) = %s - %s := by dsimp [%s, %s, %s, %s, %s, %s, %s]; grind only\n", hiStr, loStr, zN, xN, zN, xN, g1N, g2N, uN, vN, dN)
			fmt.Fprintf(&sb, "have _hX_le_Z : %s ≤ %s := by\n", xN, zN)
			fmt.Fprintf(&sb, "  by_cases _hxn : %s ≤ 0\n", xN)
			sb.WriteString("  · omega\n")
			fmt.Fprintf(&sb, "  · have _hsq_id : %s * %s - %s * %s = (%s * %s - %s * %s) * (%s * %s - %s * %s) + %s * (4 * (%s * %s) + 2 * (%s * %s) + 2 * (%s * %s) + %s) := by\n",
				zN, zN, xN, xN, g1N, vN, g2N, uN, g1N, vN, g2N, uN, sN, g1N, g2N, g1N, vN, g2N, uN, sN)
			fmt.Fprintf(&sb, "      dsimp [%s, %s, %s, %s, %s, %s, %s, %s]; grind only\n", zN, xN, sN, g1N, g2N, uN, vN, dN)
			fmt.Fprintf(&sb, "    have _hg1g2 := Int.mul_nonneg _hg1 _hg2\n")
			fmt.Fprintf(&sb, "    have _ht1 := %s (%s * %s - %s * %s)\n", hsq, g1N, vN, g2N, uN)
			fmt.Fprintf(&sb, "    have _ht2 := Int.mul_nonneg _hSnn (by omega : (0 : Int) ≤ 4 * (%s * %s) + 2 * (%s * %s) + 2 * (%s * %s) + %s)\n",
				g1N, g2N, g1N, vN, g2N, uN, sN)
			fmt.Fprintf(&sb, "    have _hsq_le : %s * %s ≤ %s * %s := by omega\n", xN, xN, zN, zN)
			fmt.Fprintf(&sb, "    have _hdiff_fac : (%s - %s) * (%s + %s) = %s * %s - %s * %s := by grind only\n", zN, xN, zN, xN, zN, zN, xN, xN)
			fmt.Fprintf(&sb, "    have _hxp : (0 : Int) < %s + %s := by omega\n", zN, xN)
			fmt.Fprintf(&sb, "    by_cases _hbad : %s - %s < 0\n", zN, xN)
			fmt.Fprintf(&sb, "    · have _hneg : (%s - %s) * (%s + %s) < 0 := Int.mul_neg_of_neg_of_pos _hbad _hxp\n", zN, xN, zN, xN)
			sb.WriteString("      omega\n")
			sb.WriteString("    · omega\n")
			fmt.Fprintf(&sb, "have _hznx : (0 : Int) ≤ %s - %s := by omega\n", zN, xN)
			fmt.Fprintf(&sb, "have _hdnn : (0 : Int) ≤ (%s) - (%s) := _hdiff_id.symm ▸ _hznx\n", hiStr, loStr)
			sb.WriteString("exact Int.le_of_sub_nonneg _hdnn")
			return sb.String(), true
		}
	}
	return "", false
}

func synthIntQuadConstraintCone(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, used map[string]bool) (string, bool) {
	if proof, ok := synthIntLorentzReverseCS(order, topHypNames, rcasesLines, hyps, loNode, hiNode, diff, used); ok {
		return proof, true
	}
	// General S-procedure multiplier certificate: diff = SOS + sum c_i * g_i (and c_ij * g_i * g_j).
	deg := diff.totalDegree()
	if deg < 2 || deg > 6 || deg%2 != 0 || len(hyps) == 0 || len(hyps) > 4 || len(order) > 6 {
		return "", false
	}
	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	type gFact struct {
		poly *ratPoly
		expr string
		deg  int
	}
	var gFacts []gFact
	for _, h := range hyps {
		if h.cmp.op == tokEq {
			continue
		}
		loH, hiH, okN := normalizeCmpToLe(h.cmp, true)
		if !okN {
			continue
		}
		pLo, ok1 := arithToRatPoly(loH, order)
		pHi, ok2 := arithToRatPoly(hiH, order)
		if !ok1 || !ok2 {
			continue
		}
		g := pHi.sub(pLo)
		d := g.totalDegree()
		if d >= 2 && d <= deg {
			gFacts = append(gFacts, gFact{
				poly: g,
				expr: fmt.Sprintf("((%s) - (%s))", renderQuotArith(hiH, idMap, true), renderQuotArith(loH, idMap, true)),
				deg:  d,
			})
		}
	}
	if len(gFacts) == 0 {
		return "", false
	}
	type mulTerm struct {
		coeff *big.Int
		poly  *ratPoly
		expr  string
		proof string
	}
	var cands [][]mulTerm
	for gi, gf := range gFacts {
		if gf.deg <= deg && gf.deg%2 == 0 {
			for _, c := range []int64{1, 2} {
				cb := big.NewInt(c)
				cands = append(cands, []mulTerm{{
					coeff: cb,
					poly:  gf.poly.mul(newRatPolyConst(order, new(big.Rat).SetInt(cb))),
					expr:  fmt.Sprintf("(%s * (%s))", cb.String(), gf.expr),
					proof: fmt.Sprintf("(Int.mul_nonneg (by decide : (0 : Int) ≤ %s) _hgf%d)", cb.String(), gi),
				}})
			}
		}
	}
	for i := 0; i < len(gFacts); i++ {
		for j := i; j < len(gFacts); j++ {
			if gFacts[i].deg+gFacts[j].deg == deg {
				prod := gFacts[i].poly.mul(gFacts[j].poly)
				cands = append(cands, []mulTerm{{
					coeff: big.NewInt(1),
					poly:  prod,
					expr:  fmt.Sprintf("((%s) * (%s))", gFacts[i].expr, gFacts[j].expr),
					proof: fmt.Sprintf("(Int.mul_nonneg _hgf%d _hgf%d)", i, j),
				}})
			}
		}
	}
	loStr := renderQuotArith(loNode, idMap, true)
	hiStr := renderQuotArith(hiNode, idMap, true)
	for _, cand := range cands {
		rem := diff
		for _, mt := range cand {
			rem = rem.sub(mt.poly)
		}
		if len(rem.terms) == 0 || rem.totalDegree()%2 != 0 {
			continue
		}
		res := SynthesizeSOS(rem.format(), "0", order)
		if !res.found || len(res.terms) == 0 {
			continue
		}
		scale, cleared, okC := clearSOSTermDenominators(res.terms, order)
		if !okC || !verifyClearedSOSIdentity(rem, scale, cleared) {
			continue
		}
		hsq := freshLocalName("_hsq", used)
		hid := freshLocalName("_hid", used)
		hnm := freshLocalName("_hnm", used)
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
		for _, rc := range rcasesLines {
			sb.WriteString(rc)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "have %s : ∀ _t : Int, (0 : Int) ≤ _t * _t := fun _t => by\n", hsq)
		sb.WriteString("  rcases Int.le_total 0 _t with _h | _h\n")
		sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
		sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
		var sumParts []string
		var qExprs []string
		for _, ct := range cleared {
			qe := formatIntRatPoly(ct.poly, idMap)
			qExprs = append(qExprs, qe)
			sq := fmt.Sprintf("((%s) * (%s))", qe, qe)
			if ct.weight.Cmp(big.NewInt(1)) == 0 {
				sumParts = append(sumParts, sq)
			} else {
				sumParts = append(sumParts, fmt.Sprintf("(%s * %s)", ct.weight.String(), sq))
			}
		}
		for i, gf := range gFacts {
			fmt.Fprintf(&sb, "have _hgf%d : (0 : Int) ≤ %s := by omega\n", i, gf.expr)
		}
		for i, mt := range cand {
			sumParts = append(sumParts, fmt.Sprintf("(%s * %s)", scale.String(), mt.expr))
			fmt.Fprintf(&sb, "have _ex%d : (0 : Int) ≤ %s := %s\n", i, mt.expr, mt.proof)
		}
		lhsScaled := fmt.Sprintf("((%s) - (%s))", hiStr, loStr)
		if scale.Cmp(big.NewInt(1)) != 0 {
			lhsScaled = fmt.Sprintf("(%s * ((%s) - (%s)))", scale.String(), hiStr, loStr)
		}
		fmt.Fprintf(&sb, "have %s : %s = %s := by grind only\n", hid, lhsScaled, strings.Join(sumParts, " + "))
		for i, qe := range qExprs {
			fmt.Fprintf(&sb, "have _qs%d := %s (%s)\n", i, hsq, qe)
		}
		if scale.Cmp(big.NewInt(1)) == 0 {
			sb.WriteString("omega")
		} else {
			fmt.Fprintf(&sb, "have %s : ∀ _a _b : Int, (0 : Int) < _a → (0 : Int) ≤ _a * _b → (0 : Int) ≤ _b := fun _a _b _ha _hab => by\n", hnm)
			sb.WriteString("  by_cases _hb : _b < 0\n")
			sb.WriteString("  · have _hneg : _a * _b < 0 := Int.mul_neg_of_pos_of_neg _ha _hb\n")
			sb.WriteString("    omega\n")
			sb.WriteString("  · omega\n")
			fmt.Fprintf(&sb, "have _hp : (0 : Int) ≤ %s := by omega\n", lhsScaled)
			fmt.Fprintf(&sb, "have _hd := %s (%s : Int) ((%s) - (%s)) (by decide) _hp\n", hnm, scale.String(), hiStr, loStr)
			sb.WriteString("omega")
		}
		return sb.String(), true
	}
	return "", false
}

// ============================================================================
// Wave 2 General Upgrades: Let-Binding Expansion, Shift-Invariant Chains,
// Factorable n-Variable Power-Mean AM-GM, and Signed 4-Term AM-GM
// ============================================================================

var reLetIdentWord = regexp.MustCompile(`\b[A-Za-z_][A-Za-z0-9_]*\b`)

// expandLeadingLetsPoly expands non-recursive value `let name := rhs` bindings
// located after leading `∀` binders in a polynomial statement (separated by
// newlines or `;`). Returns the expanded statement and the list of expanded names.
func expandLeadingLetsPoly(stmt string) (expanded string, letNames []string, hasLet bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	if !strings.Contains(norm, "let ") || strings.Contains(norm, "let rec ") {
		return stmt, nil, false
	}
	// Do not touch lambda `let` definitions (`fun ... =>`); those are handled by rat_field / composer.
	var prefixParts []string
	rest := norm
	// Locate the first `let ` token at top level (depth 0 of parens).
	depth := 0
	letStart := -1
	for i := 0; i < len(rest); i++ {
		switch rest[i] {
		case '(':
			depth++
		case ')':
			if depth > 0 {
				depth--
			}
		}
		if depth == 0 && strings.HasPrefix(rest[i:], "let ") {
			prevOK := i == 0 || rest[i-1] == ' ' || rest[i-1] == '\n' || rest[i-1] == '\t' || rest[i-1] == ',' || rest[i-1] == ';'
			if prevOK {
				letStart = i
				break
			}
		}
	}
	if letStart < 0 {
		return stmt, nil, false
	}
	prefix := rest[:letStart]
	tail := rest[letStart:]

	// Only expand non-recursive value bindings before the final proposition.
	// Split tail sequentially on leading `let <name> [: <ty>] := <rhs> (\n|;)`.
	type letDef struct {
		name string
		rhs  string
	}
	var defs []letDef
	cur := tail
	for {
		curTrim := strings.TrimLeft(cur, " \t\n")
		if !strings.HasPrefix(curTrim, "let ") {
			cur = curTrim
			break
		}
		afterLet := strings.TrimLeft(curTrim[len("let "):], " \t")
		if strings.HasPrefix(afterLet, "rec ") {
			return stmt, nil, false
		}
		// Extract identifier name.
		ni := 0
		for ni < len(afterLet) && (isIdentCharByte(afterLet[ni])) {
			ni++
		}
		if ni == 0 {
			return stmt, nil, false
		}
		name := afterLet[:ni]
		afterName := strings.TrimLeft(afterLet[ni:], " \t")
		if strings.HasPrefix(afterName, ":") {
			eqIdx := strings.Index(afterName, ":=")
			if eqIdx < 0 {
				return stmt, nil, false
			}
			afterName = strings.TrimLeft(afterName[eqIdx:], " \t")
		}
		if !strings.HasPrefix(afterName, ":=") {
			return stmt, nil, false
		}
		rhsStart := strings.TrimLeft(afterName[2:], " \t")
		if strings.HasPrefix(rhsStart, "fun ") || strings.HasPrefix(rhsStart, "fun(") {
			return stmt, nil, false
		}
		// Scan rhs up to `;` or `\n` at paren depth 0.
		d := 0
		end := -1
		for i := 0; i < len(rhsStart); i++ {
			ch := rhsStart[i]
			switch ch {
			case '(':
				d++
			case ')':
				if d > 0 {
					d--
				}
			case ';', '\n':
				if d == 0 {
					end = i
				}
			}
			if end >= 0 {
				break
			}
		}
		if end < 0 {
			return stmt, nil, false
		}
		rhs := strings.TrimSpace(rhsStart[:end])
		if rhs == "" || strings.Contains(rhs, " if ") || strings.HasPrefix(rhs, "if ") || strings.Contains(rhs, "match ") {
			return stmt, nil, false
		}
		defs = append(defs, letDef{name: name, rhs: rhs})
		cur = rhsStart[end+1:]
	}
	if len(defs) == 0 || strings.TrimSpace(cur) == "" {
		return stmt, nil, false
	}

	// Expand in declaration order so later `let` definitions may reference earlier ones.
	resolved := make(map[string]string, len(defs))
	for _, d := range defs {
		expRHS := reLetIdentWord.ReplaceAllStringFunc(d.rhs, func(tok string) string {
			if rep, ok := resolved[tok]; ok {
				return "(" + rep + ")"
			}
			return tok
		})
		resolved[d.name] = expRHS
		letNames = append(letNames, d.name)
	}
	expBody := reLetIdentWord.ReplaceAllStringFunc(cur, func(tok string) string {
		if rep, ok := resolved[tok]; ok {
			return "(" + rep + ")"
		}
		return tok
	})
	prefixParts = append(prefixParts, prefix, expBody)
	expanded = strings.Join(prefixParts, "")
	return expanded, letNames, true
}

func isIdentCharByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == '\''
}

func synthPolyWithLetExpansion(stmt string) (string, bool) {
	expanded, letNames, ok := expandLeadingLetsPoly(stmt)
	if !ok {
		return "", false
	}
	// Parse outer binder names from the prefix before `let ` so we can apply the expanded theorem cleanly.
	toks, err := lexCex(expanded)
	if err != nil {
		return "", false
	}
	isInt := strings.Contains(expanded, ": Int")
	isNat := strings.Contains(expanded, ": Nat")
	if isInt == isNat {
		return "", false
	}
	wantType := "Nat"
	if isInt {
		wantType = "Int"
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: isInt, allowCasts: isInt}
	order, err := p.parseQuantifiersOfType(wantType)
	if err != nil || len(order) == 0 || len(order) > 8 {
		return "", false
	}
	// Ensure no leading hypotheses sit outside `let` in this wrapper (simple `∀ vars, let ...; conc`).
	if strings.Contains(strings.Split(stmt, "let ")[0], "→") || strings.Contains(strings.Split(stmt, "let ")[0], "->") {
		return "", false
	}
	inner, okInner := synthPolyEqualityOrInequality(expanded)
	if !okInner {
		return "", false
	}
	used := make(map[string]bool, len(order)+len(letNames)+4)
	for _, v := range order {
		used[v] = true
	}
	hLet := freshLocalName("_hlet_main", used)
	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : %s := by\n", hLet, strings.ReplaceAll(expanded, "\n", " "))
	sb.WriteString(indentBlock(inner, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	fmt.Fprintf(&sb, "exact %s %s", hLet, strings.Join(order, " "))
	_ = letNames
	return sb.String(), true
}

// synthSignedFourTermAMGMIntProof emits a pure core Lean 4 proof for any
// globally nonnegative 4-term signed monomial AM-GM identity over Int/Nat:
//
//	A^2 + B^2 + C^2 + D^2 ± 4*M ≥ 0  (where A*B = g*u^2, C*D = g*v^2, g*u*v = M).
func synthSignedFourTermAMGMIntProof(order []string, loNode, hiNode arithNode, diff *ratPoly, isInt bool) (string, bool) {
	m, ok := matchSignedFourTermAMGM(diff)
	if !ok {
		return "", false
	}
	idMap := make(map[string]string, len(order))
	castMap := make(map[string]string, len(order))
	used := make(map[string]bool, len(order)+12)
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
	loInt, hiInt := loStr, hiStr
	if !isInt {
		loInt = fmt.Sprintf("((%s : Nat) : Int)", loStr)
		hiInt = fmt.Sprintf("((%s : Nat) : Int)", hiStr)
	}
	// Clear scale rational: scale * diff = A^2+B^2+C^2+D^2 ± 4M => num*diff = den*(...).
	sNum := m.scale.Num()
	sDen := m.scale.Denom()
	if sNum.Sign() <= 0 || sDen.Sign() <= 0 {
		return "", false
	}
	aE := formatMonomialExpr(order, m.A, castMap)
	bE := formatMonomialExpr(order, m.B, castMap)
	cE := formatMonomialExpr(order, m.C, castMap)
	dE := formatMonomialExpr(order, m.D, castMap)
	gE := formatMonomialExpr(order, m.G, castMap)
	uE := formatMonomialExpr(order, m.U, castMap)
	vE := formatMonomialExpr(order, m.V, castMap)

	lhsScaled := fmt.Sprintf("((%s) - (%s))", hiInt, loInt)
	if sNum.Cmp(big.NewInt(1)) != 0 {
		lhsScaled = fmt.Sprintf("(%s * ((%s) - (%s)))", sNum.String(), hiInt, loInt)
	}
	wrapDen := func(rhs string) string {
		if sDen.Cmp(big.NewInt(1)) == 0 {
			return rhs
		}
		return fmt.Sprintf("(%s * (%s))", sDen.String(), rhs)
	}

	posOp1, posOp2 := "-", "-"
	negOp1, negOp2 := "+", "+"
	if !m.negSign {
		posOp2 = "+"
		negOp2 = "-"
	}
	rhsPos := wrapDen(fmt.Sprintf("((%s %s %s) * (%s %s %s) + (%s %s %s) * (%s %s %s) + 2 * (%s) * ((%s %s %s) * (%s %s %s)))",
		aE, posOp1, bE, aE, posOp1, bE,
		cE, posOp1, dE, cE, posOp1, dE,
		gE, uE, posOp2, vE, uE, posOp2, vE))
	rhsNeg := wrapDen(fmt.Sprintf("((%s %s %s) * (%s %s %s) + (%s %s %s) * (%s %s %s) + 2 * (-(%s)) * ((%s %s %s) * (%s %s %s)))",
		aE, negOp1, bE, aE, negOp1, bE,
		cE, negOp1, dE, cE, negOp1, dE,
		gE, uE, negOp2, vE, uE, negOp2, vE))

	hsq := freshLocalName("_hsq", used)
	hg := freshLocalName("_hg", used)
	hid := freshLocalName("_hid", used)
	hdnn := freshLocalName("_hdnn", used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	fmt.Fprintf(&sb, "have %s : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n", hsq)
	sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
	sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
	fmt.Fprintf(&sb, "have %s : (0 : Int) ≤ %s := by\n", hdnn, lhsScaled)
	fmt.Fprintf(&sb, "  rcases Int.le_total 0 (%s) with %s | %s\n", gE, hg, hg)
	fmt.Fprintf(&sb, "  · have %s : %s = %s := by grind only\n", hid, lhsScaled, rhsPos)
	fmt.Fprintf(&sb, "    have _s1 := %s (%s %s %s)\n", hsq, aE, posOp1, bE)
	fmt.Fprintf(&sb, "    have _s2 := %s (%s %s %s)\n", hsq, cE, posOp1, dE)
	fmt.Fprintf(&sb, "    have _s3 := %s (%s %s %s)\n", hsq, uE, posOp2, vE)
	fmt.Fprintf(&sb, "    have _t3 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) %s) _s3\n", hg)
	fmt.Fprintf(&sb, "    have _sum := Int.add_nonneg (Int.add_nonneg _s1 _s2) _t3\n")
	if sDen.Cmp(big.NewInt(1)) == 0 {
		fmt.Fprintf(&sb, "    exact %s.symm ▸ _sum\n", hid)
	} else {
		fmt.Fprintf(&sb, "    exact %s.symm ▸ Int.mul_nonneg (by decide : (0 : Int) ≤ %s) _sum\n", hid, sDen.String())
	}
	fmt.Fprintf(&sb, "  · have %s : %s = %s := by grind only\n", hid, lhsScaled, rhsNeg)
	fmt.Fprintf(&sb, "    have _hgn : (0 : Int) ≤ -(%s) := by omega\n", gE)
	fmt.Fprintf(&sb, "    have _s1 := %s (%s %s %s)\n", hsq, aE, negOp1, bE)
	fmt.Fprintf(&sb, "    have _s2 := %s (%s %s %s)\n", hsq, cE, negOp1, dE)
	fmt.Fprintf(&sb, "    have _s3 := %s (%s %s %s)\n", hsq, uE, negOp2, vE)
	fmt.Fprintf(&sb, "    have _t3 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) _hgn) _s3\n")
	fmt.Fprintf(&sb, "    have _sum := Int.add_nonneg (Int.add_nonneg _s1 _s2) _t3\n")
	if sDen.Cmp(big.NewInt(1)) == 0 {
		fmt.Fprintf(&sb, "    exact %s.symm ▸ _sum\n", hid)
	} else {
		fmt.Fprintf(&sb, "    exact %s.symm ▸ Int.mul_nonneg (by decide : (0 : Int) ≤ %s) _sum\n", hid, sDen.String())
	}
	if sNum.Cmp(big.NewInt(1)) == 0 {
		if isInt {
			fmt.Fprintf(&sb, "exact Int.le_of_sub_nonneg %s", hdnn)
		} else {
			fmt.Fprintf(&sb, "exact Int.ofNat_le.mp (Int.le_of_sub_nonneg %s)", hdnn)
		}
	} else {
		fmt.Fprintf(&sb, "have _hsub : (0 : Int) ≤ (%s) - (%s) := by\n", hiInt, loInt)
		fmt.Fprintf(&sb, "  by_cases _hn : (%s) - (%s) < 0\n", hiInt, loInt)
		fmt.Fprintf(&sb, "  · have _hb := Int.mul_neg_of_pos_of_neg (by decide : (0 : Int) < %s) _hn\n", sNum.String())
		sb.WriteString("    omega\n")
		sb.WriteString("  · omega\n")
		if isInt {
			sb.WriteString("exact Int.le_of_sub_nonneg _hsub")
		} else {
			sb.WriteString("exact Int.ofNat_le.mp (Int.le_of_sub_nonneg _hsub)")
		}
	}
	return sb.String(), true
}

// synthIntShiftChainSub lifts shift-invariant Int inequalities guarded by a
// spanning chain of difference lower bounds (e.g. a < b → b < c → c < d → d < e)
// by substituting x_k = anchor + offset_k + sum_{i<k} g_i with g_i : Nat.
func synthIntShiftChainSub(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, baseUsed map[string]bool) (string, bool) {
	if len(topHypNames) == 0 {
		return "", false
	}
	activeVars := ratPolyUsedVars(diff)
	n := len(activeVars)
	if n < 2 || n > 8 {
		return "", false
	}
	activeSet := make(map[string]bool, n)
	for _, v := range activeVars {
		activeSet[v] = true
	}

	type diffEdge struct {
		loVar   string
		hiVar   string
		minStep *big.Int // hiVar - loVar >= minStep
	}
	var edges []diffEdge
	for _, h := range hyps {
		loH, hiH, okN := normalizeCmpToLe(h.cmp, true)
		if !okN {
			continue
		}
		pLoH, okL := arithToRatPoly(loH, order)
		pHiH, okH := arithToRatPoly(hiH, order)
		if !okL || !okH {
			continue
		}
		d := pHiH.sub(pLoH)
		// Match d = 1*hiVar - 1*loVar - minStep >= 0.
		if d.totalDegree() != 1 || len(d.terms) < 2 || len(d.terms) > 3 {
			continue
		}
		var posV, negV string
		constVal := big.NewInt(0)
		okE := true
		for k, c := range d.terms {
			exps := parseMonoKey(k, len(order))
			deg := 0
			vi := -1
			for idx, ex := range exps {
				if ex > 0 {
					deg += ex
					vi = idx
				}
			}
			if deg == 0 {
				if !c.IsInt() {
					okE = false
					break
				}
				constVal = new(big.Int).Neg(c.Num())
			} else if deg == 1 {
				if !activeSet[order[vi]] {
					okE = false
					break
				}
				if c.Cmp(big.NewRat(1, 1)) == 0 && posV == "" {
					posV = order[vi]
				} else if c.Cmp(big.NewRat(-1, 1)) == 0 && negV == "" {
					negV = order[vi]
				} else {
					okE = false
					break
				}
			} else {
				okE = false
				break
			}
		}
		if okE && posV != "" && negV != "" && posV != negV {
			edges = append(edges, diffEdge{loVar: negV, hiVar: posV, minStep: constVal})
		}
	}
	if len(edges) < n-1 {
		return "", false
	}

	// Build a spanning directed chain (preferring root with in-degree 0).
	hasIn := make(map[string]bool, n)
	adj := make(map[string][]diffEdge, n)
	for _, e := range edges {
		adj[e.loVar] = append(adj[e.loVar], e)
		hasIn[e.hiVar] = true
	}
	var root string
	for _, v := range activeVars {
		if !hasIn[v] {
			root = v
			break
		}
	}
	if root == "" {
		return "", false
	}

	// BFS spanning tree from root.
	visited := map[string]bool{root: true}
	parentEdge := make(map[string]diffEdge, n)
	var treeEdges []diffEdge
	queue := []string{root}
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		for _, e := range adj[u] {
			if !visited[e.hiVar] {
				visited[e.hiVar] = true
				parentEdge[e.hiVar] = e
				treeEdges = append(treeEdges, e)
				queue = append(queue, e.hiVar)
			}
		}
	}
	if len(treeEdges) != n-1 {
		return "", false
	}

	used := make(map[string]bool, len(baseUsed)+3*n+8)
	for k, v := range baseUsed {
		used[k] = v
	}
	gapVars := make([]string, n-1)
	edgeGapIdx := make(map[string]int, n-1)
	for i, e := range treeEdges {
		gapVars[i] = freshLocalName(fmt.Sprintf("_g%d", i), used)
		edgeGapIdx[e.hiVar] = i
	}
	anchorVar := freshLocalName("_anch", used)
	allSubVars := append([]string{anchorVar}, gapVars...)

	// Build polynomial substitution for every variable in order.
	subs := make([]*ratPoly, len(order))
	var polyFor func(v string) *ratPoly
	polyFor = func(v string) *ratPoly {
		if v == root {
			p := newRatPoly(allSubVars)
			e := make([]int, len(allSubVars))
			e[0] = 1
			p.setExp(e, big.NewRat(1, 1))
			return p
		}
		pe := parentEdge[v]
		base := polyFor(pe.loVar)
		gIdx := edgeGapIdx[v]
		gp := newRatPoly(allSubVars)
		eg := make([]int, len(allSubVars))
		eg[1+gIdx] = 1
		gp.setExp(eg, big.NewRat(1, 1))
		if pe.minStep.Sign() != 0 {
			gp.addExp(make([]int, len(allSubVars)), new(big.Rat).SetInt(pe.minStep))
		}
		return base.add(gp)
	}
	for i, v := range order {
		if activeSet[v] {
			subs[i] = polyFor(v)
		} else {
			subs[i] = newRatPoly(allSubVars)
		}
	}
	subbed := substituteRatPoly(diff, allSubVars, subs)
	// Require anchorVar (index 0) to cancel completely (shift invariance!).
	for k, c := range subbed.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if parseMonoKey(k, len(allSubVars))[0] != 0 {
			return "", false
		}
	}
	diffNat, okR := restrictRatPoly(subbed, gapVars)
	if !okR {
		return "", false
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	loIntStr := renderQuotArith(loNode, idMap, true)
	hiIntStr := renderQuotArith(hiNode, idMap, true)
	natIdMap := make(map[string]string, len(gapVars))
	for _, gv := range gapVars {
		natIdMap[gv] = gv
	}

	emitObtains := func(sb *strings.Builder) {
		for i, e := range treeEdges {
			heq := freshLocalName(fmt.Sprintf("_hge%d", i), used)
			var expr string
			switch e.minStep.Sign() {
			case 0:
				expr = fmt.Sprintf("%s - %s", e.hiVar, e.loVar)
			case 1:
				expr = fmt.Sprintf("%s - %s - %s", e.hiVar, e.loVar, e.minStep.String())
			default:
				absS := new(big.Int).Neg(e.minStep)
				expr = fmt.Sprintf("%s - %s + %s", e.hiVar, e.loVar, absS.String())
			}
			fmt.Fprintf(sb, "obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s by omega)\n", gapVars[i], heq, expr)
		}
	}

	if isIntPolyAllNonneg(diffNat) {
		posNode := ratPolyToNatArithNode(diffNat)
		posStr := renderQuotArith(posNode, natIdMap, false)
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
		for _, rc := range rcasesLines {
			sb.WriteString(rc + "\n")
		}
		emitObtains(&sb)
		if len(diffNat.terms) == 0 {
			fmt.Fprintf(&sb, "have _hid : (%s) - (%s) = (0 : Int) := by grind\n", hiIntStr, loIntStr)
		} else {
			fmt.Fprintf(&sb, "have _hnn : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _\n", posStr)
			fmt.Fprintf(&sb, "have _hid : (%s) - (%s) = ((%s : Nat) : Int) := by grind\n", hiIntStr, loIntStr, posStr)
		}
		sb.WriteString("omega")
		return sb.String(), true
	}

	pPos, pNeg, okSp := splitIntRatPoly(diffNat)
	if !okSp {
		return "", false
	}
	posNode := ratPolyToNatArithNode(pPos)
	negNode := ratPolyToNatArithNode(pNeg)
	innerProof, okIn := synthPolyInequalityCore(gapVars, negNode, posNode, pNeg, pPos, false)
	if !okIn {
		return "", false
	}
	posStr := renderQuotArith(posNode, natIdMap, false)
	negStr := renderQuotArith(negNode, natIdMap, false)
	hNat := freshLocalName("_hnat", used)
	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ≤ %s := by\n", hNat, strings.Join(gapVars, " "), negStr, posStr)
	sb.WriteString(indentBlock(innerProof, "  ") + "\n")
	fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
	for _, rc := range rcasesLines {
		sb.WriteString(rc + "\n")
	}
	emitObtains(&sb)
	fmt.Fprintf(&sb, "have _hle : ((%s : Nat) : Int) ≤ ((%s : Nat) : Int) := Int.ofNat_le.mpr (%s %s)\n", negStr, posStr, hNat, strings.Join(gapVars, " "))
	fmt.Fprintf(&sb, "have _hid : (%s) - (%s) = ((%s : Nat) : Int) - ((%s : Nat) : Int) := by grind\n", hiIntStr, loIntStr, posStr, negStr)
	sb.WriteString("omega")
	return sb.String(), true
}

// synthPowerMeanAMGM proves general n-variable power-mean AM-GM inequalities
// `∑_{i=1}^n x_i^n ≥ n * ∏_{i=1}^n x_i` (with optional positive scalar c > 0)
// for nonnegative Int/Nat variables whenever n factors into 2s and 3s (2,3,4,6,8,9,12,...).
func synthPowerMeanAMGM(order, topHypNames, rcasesLines []string, hyps []peeledCmpHyp, loNode, hiNode arithNode, diff *ratPoly, isInt bool, baseUsed map[string]bool) (string, bool) {
	activeVars := ratPolyUsedVars(diff)
	n := len(activeVars)
	if n < 2 || n > 12 || len(diff.terms) != n+1 {
		return "", false
	}
	// Check n is 2^a * 3^b.
	tmpN := n
	for tmpN%2 == 0 {
		tmpN /= 2
	}
	for tmpN%3 == 0 {
		tmpN /= 3
	}
	if tmpN != 1 {
		return "", false
	}
	// For Int, require every active variable has a >= 0 lower bound hypothesis.
	if isInt {
		constBounds, _ := extractIntVarConstLowerBounds(order, hyps)
		for _, v := range activeVars {
			b, ok := constBounds[v]
			if !ok || b.Sign() < 0 {
				return "", false
			}
		}
	}
	// Match diff = c * (sum x_i^n - n * prod x_i) with c > 0 integer.
	var c *big.Rat
	allOne := make([]int, len(order))
	activeSet := make(map[string]bool, n)
	for _, v := range activeVars {
		activeSet[v] = true
	}
	for i, v := range order {
		if activeSet[v] {
			allOne[i] = 1
		}
	}
	crossKey := monoKey(allOne)
	crossCoeff, okCross := diff.terms[crossKey]
	if !okCross || crossCoeff.Sign() >= 0 || !crossCoeff.IsInt() {
		return "", false
	}
	nRat := big.NewRat(int64(n), 1)
	c = new(big.Rat).Quo(new(big.Rat).Neg(crossCoeff), nRat)
	if c.Sign() <= 0 || !c.IsInt() {
		return "", false
	}
	for i, v := range order {
		if !activeSet[v] {
			continue
		}
		e := make([]int, len(order))
		e[i] = n
		coeff, ok := diff.terms[monoKey(e)]
		if !ok || coeff.Cmp(c) != 0 {
			return "", false
		}
	}

	used := make(map[string]bool, len(baseUsed)+16)
	for k, v := range baseUsed {
		used[k] = v
	}
	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	loStr := renderQuotArith(loNode, idMap, isInt)
	hiStr := renderQuotArith(hiNode, idMap, isInt)
	loInt, hiInt := loStr, hiStr
	if !isInt {
		loInt = fmt.Sprintf("((%s : Nat) : Int)", loStr)
		hiInt = fmt.Sprintf("((%s : Nat) : Int)", hiStr)
	}

	// Recursive builder returning a proof term for `k * ∏ t_i ≤ ∑ t_i^k` over Int.
	h2 := freshLocalName("_hamgm2", used)
	h3 := freshLocalName("_hamgm3", used)
	hsq := freshLocalName("_hsq", used)
	hpowNN := freshLocalName("_hpow_nn", used)
	hpowMul := freshLocalName("_hpow_mul", used)
	needH2 := false
	needH3 := false
	var stepLines []string
	var buildAMGM func(terms []string, nnProofs []string) (proofName string, ok bool)
	buildAMGM = func(terms []string, nnProofs []string) (string, bool) {
		k := len(terms)
		if k == 2 {
			needH2 = true
			pn := freshLocalName("_ham", used)
			stepLines = append(stepLines, fmt.Sprintf("have %s := %s (%s) (%s) %s %s", pn, h2, terms[0], terms[1], nnProofs[0], nnProofs[1]))
			return pn, true
		}
		if k == 3 {
			needH3 = true
			pn := freshLocalName("_ham", used)
			stepLines = append(stepLines, fmt.Sprintf("have %s := %s (%s) (%s) (%s) %s %s %s", pn, h3, terms[0], terms[1], terms[2], nnProofs[0], nnProofs[1], nnProofs[2]))
			return pn, true
		}
		// Factor k = p * q where p ∈ {2, 3}.
		p := 2
		if k%2 != 0 {
			p = 3
		}
		q := k / p
		groupProds := make([]string, p)
		groupNN := make([]string, p)
		groupProofs := make([]string, p)
		for g := 0; g < p; g++ {
			subT := make([]string, q)
			subNN := make([]string, q)
			var prodStr string
			var prodNN string
			for j := 0; j < q; j++ {
				t := terms[g*q+j]
				nn := nnProofs[g*q+j]
				subT[j] = fmt.Sprintf("(%s) ^ %d", t, p)
				pnn := freshLocalName("_htnn", used)
				stepLines = append(stepLines, fmt.Sprintf("have %s : (0 : Int) ≤ (%s) ^ %d := %s (%s) %d %s", pnn, t, p, hpowNN, t, p, nn))
				subNN[j] = pnn
				if j == 0 {
					prodStr = t
					prodNN = nn
				} else {
					nextNN := freshLocalName("_hpnn", used)
					stepLines = append(stepLines, fmt.Sprintf("have %s : (0 : Int) ≤ (%s) * (%s) := Int.mul_nonneg %s %s", nextNN, prodStr, t, prodNN, nn))
					prodStr = fmt.Sprintf("(%s) * (%s)", prodStr, t)
					prodNN = nextNN
				}
			}
			gp, okG := buildAMGM(subT, subNN)
			if !okG {
				return "", false
			}
			groupProds[g] = prodStr
			groupNN[g] = prodNN
			groupProofs[g] = gp
		}
		outerPr, okO := buildAMGM(groupProds, groupNN)
		if !okO {
			return "", false
		}
		// Build explicit linear proof connecting groupProofs + q * outerPr.
		pn := freshLocalName("_ham", used)
		var gAllTerms []string
		for _, t := range terms {
			gAllTerms = append(gAllTerms, fmt.Sprintf("(%s) ^ %d", t, k))
		}
		var gAllProd string
		for i, t := range terms {
			if i == 0 {
				gAllProd = t
			} else {
				gAllProd = fmt.Sprintf("%s * %s", gAllProd, t)
			}
		}
		groupRewritten := make([]string, p)
		for g := 0; g < p; g++ {
			var gRws []string
			var subProdParts []string
			var subTerms []string
			for j := 0; j < q; j++ {
				subProdParts = append(subProdParts, fmt.Sprintf("(%s) ^ %d", terms[g*q+j], p))
				subTerms = append(subTerms, fmt.Sprintf("((%s) ^ %d) ^ %d", terms[g*q+j], p, q))
			}
			peqName := fmt.Sprintf("_hpeq_%s", groupProofs[g])
			var gTargetTerms []string
			for j := 0; j < q; j++ {
				gTargetTerms = append(gTargetTerms, fmt.Sprintf("(%s) ^ %d", terms[g*q+j], k))
			}
			grName := freshLocalName("_hgr", used)
			stepLines = append(stepLines, fmt.Sprintf("have %s : (%d : Int) * (%s) ^ %d ≤ %s := by\n  have %s : (%d : Int) * (%s) = (%d : Int) * (%s) ^ %d := by grind only\n  have _hrhs : %s = %s := by grind only\n  rw [← %s, ← _hrhs]; exact %s",
				grName, q, groupProds[g], p, strings.Join(gTargetTerms, " + "),
				peqName, q, strings.Join(subProdParts, " * "), q, groupProds[g], p,
				strings.Join(subTerms, " + "), strings.Join(gTargetTerms, " + "),
				peqName, groupProofs[g]))
			_ = gRws
			groupRewritten[g] = grName
		}
		var subSums []string
		for g := 0; g < p; g++ {
			subSums = append(subSums, fmt.Sprintf("(%d : Int) * (%s) ^ %d", q, groupProds[g], p))
		}
		gProdEq := fmt.Sprintf("_hgprod_%s", outerPr)
		gProdParts := strings.Join(groupProds, " * ")
		var outerRhsParts []string
		for g := 0; g < p; g++ {
			outerRhsParts = append(outerRhsParts, fmt.Sprintf("(%s) ^ %d", groupProds[g], p))
		}
		outerScaled := fmt.Sprintf("_hoeq_%s", outerPr)
		stepLines = append(stepLines, fmt.Sprintf("have %s : (%d : Int) * (%s) ≤ %s := by\n  have _hm := Int.mul_le_mul_of_nonneg_left %s (by decide : (0 : Int) ≤ %d)\n  have %s : (%d : Int) * (%s) = (%d : Int) * ((%d : Int) * (%s)) := by grind only\n  have _hrh : %s = (%d : Int) * (%s) := by grind only\n  have %s : (%d : Int) * (%s) ≤ %s := by simp only [%s, _hrh]; simpa only [Int.mul_assoc] using _hm\n  have _hsum_grp : %s ≤ %s := by omega\n  omega",
			pn, k, gAllProd, strings.Join(gAllTerms, " + "),
			outerPr, q,
			gProdEq, k, gAllProd, q, p, gProdParts,
			strings.Join(subSums, " + "), q, strings.Join(outerRhsParts, " + "),
			outerScaled, k, gAllProd, strings.Join(subSums, " + "), gProdEq,
			strings.Join(subSums, " + "), strings.Join(gAllTerms, " + ")))
		_ = groupRewritten
		return pn, true
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by\n", hsq)
	sb.WriteString("  rcases Int.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
	sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
	fmt.Fprintf(&sb, "have %s : ∀ (_x : Int) (_k : Nat), (0 : Int) ≤ _x → (0 : Int) ≤ _x ^ _k := by\n", hpowNN)
	sb.WriteString("  intro _x _k _hx; induction _k with\n")
	sb.WriteString("  | zero => rw [Int.pow_zero]; decide\n")
	sb.WriteString("  | succ _m _ih => rw [Int.pow_succ]; exact Int.mul_nonneg _ih _hx\n")
	_ = hpowMul
	var bodySB strings.Builder
	if len(topHypNames) > 0 {
		fmt.Fprintf(&bodySB, "intro %s %s\n", strings.Join(order, " "), strings.Join(topHypNames, " "))
	} else {
		fmt.Fprintf(&bodySB, "intro %s\n", strings.Join(order, " "))
	}
	for _, rc := range rcasesLines {
		bodySB.WriteString(rc + "\n")
	}
	initTerms := make([]string, n)
	initNN := make([]string, n)
	for i, v := range activeVars {
		if isInt {
			initTerms[i] = v
			nn := freshLocalName(fmt.Sprintf("_hnn%d", i), used)
			fmt.Fprintf(&bodySB, "have %s : (0 : Int) ≤ %s := by omega\n", nn, v)
			initNN[i] = nn
		} else {
			initTerms[i] = fmt.Sprintf("(%s : Int)", v)
			nn := freshLocalName(fmt.Sprintf("_hnn%d", i), used)
			fmt.Fprintf(&bodySB, "have %s : (0 : Int) ≤ (%s : Int) := Int.natCast_nonneg _\n", nn, v)
			initNN[i] = nn
		}
	}
	topPr, okTop := buildAMGM(initTerms, initNN)
	if !okTop {
		return "", false
	}
	if needH2 {
		fmt.Fprintf(&sb, "have %s : ∀ _u _v : Int, (0 : Int) ≤ _u → (0 : Int) ≤ _v → 2 * (_u * _v) ≤ _u ^ 2 + _v ^ 2 := by\n", h2)
		fmt.Fprintf(&sb, "  intro _u _v _ _\n  have _hd : (_u ^ 2 + _v ^ 2) - 2 * (_u * _v) = (_u - _v) * (_u - _v) := by grind only\n  have _hs := %s (_u - _v)\n  omega\n", hsq)
	}
	if needH3 {
		fmt.Fprintf(&sb, "have %s : ∀ _u _v _w : Int, (0 : Int) ≤ _u → (0 : Int) ≤ _v → (0 : Int) ≤ _w → 3 * (_u * _v * _w) ≤ _u ^ 3 + _v ^ 3 + _w ^ 3 := by\n", h3)
		fmt.Fprintf(&sb, "  intro _u _v _w _hu _hv _hw\n  have _hd : 2 * ((_u ^ 3 + _v ^ 3 + _w ^ 3) - 3 * (_u * _v * _w)) = (_u + _v + _w) * ((_u - _v) * (_u - _v) + (_v - _w) * (_v - _w) + (_w - _u) * (_w - _u)) := by grind only\n")
		fmt.Fprintf(&sb, "  have _s1 := %s (_u - _v)\n  have _s2 := %s (_v - _w)\n  have _s3 := %s (_w - _u)\n", hsq, hsq, hsq)
		sb.WriteString("  have _hp := Int.mul_nonneg (show (0 : Int) ≤ _u + _v + _w by omega) (show (0 : Int) ≤ (_u - _v) * (_u - _v) + (_v - _w) * (_v - _w) + (_w - _u) * (_w - _u) by omega)\n")
		sb.WriteString("  omega\n")
	}
	sb.WriteString(bodySB.String())
	for _, ln := range stepLines {
		sb.WriteString(ln + "\n")
	}
	var sumStrs []string
	var prodStr string
	for i, t := range initTerms {
		sumStrs = append(sumStrs, fmt.Sprintf("(%s) ^ %d", t, n))
		if i == 0 {
			prodStr = t
		} else {
			prodStr = fmt.Sprintf("%s * %s", prodStr, t)
		}
	}
	cStr := c.Num().String()
	fmt.Fprintf(&sb, "have _hscaled := Int.mul_le_mul_of_nonneg_left %s (by decide : (0 : Int) ≤ %s)\n", topPr, cStr)
	fmt.Fprintf(&sb, "have _hfin : (%s) - (%s) = %s * ((%s) - (%d : Int) * (%s)) := by grind only\n", hiInt, loInt, cStr, strings.Join(sumStrs, " + "), n, prodStr)
	if isInt {
		sb.WriteString("omega")
	} else {
		fmt.Fprintf(&sb, "have _hcast : %s ≤ %s := by omega\nexact Int.ofNat_le.mp _hcast", loInt, hiInt)
	}
	return sb.String(), true
}

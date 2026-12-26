package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// SynthesizeInductionProof synthesizes a zero-AI, zero-Mathlib, pure core
// Lean 4 tactic proof body (no leading `by`) for inductive Nat inequalities:
//   - Threshold & unconditional exponential-vs-polynomial inequalities over Nat
//     (`∀ n : Nat, K ≤ n → P(n) < b ^ n`, `≤`, shifted exponents `b ^ (a*n + c)`,
//     automatic finite base-case peeling when step positivity starts at K_step > K)
//   - Generalized parametric Bernoulli inequalities over Nat (linear, quadratic,
//     cubic, and higher-order falling-factorial forms with arbitrary `1 + x`,
//     `x + 1`, or `a + b*x` bases and optional thresholds)
//   - Power-monotonicity, base/exponent comparison, and parametric base-lifting
//     induction inequalities over Nat (`a ≤ b → a ^ n ≤ b ^ n`,
//     `a < b → 1 ≤ n → a ^ n < b ^ n`, `1 ≤ a → 1 ≤ a ^ n`, `1 ≤ b ^ n`,
//     `1 ≤ a → m ≤ n → a ^ m ≤ a ^ n`, `2 ≤ a → m < n → a ^ m < a ^ n`)
//   - Factorial (`noetherFact`) threshold inequalities over Nat
//     (`K ≤ n → b ^ n < noetherFact n`, `P(n) ≤/< noetherFact (n + d)`,
//     `1 ≤ noetherFact n`, `n ≤ noetherFact n`, `m ≤ n → noetherFact m ≤ noetherFact n`)
//
// Every candidate is symbolically and arithmetically verified in Go before
// emitting Lean tactics so false threshold claims cleanly return ("", false).
func SynthesizeInductionProof(stmt string) (string, bool) {
	// Fast reject constructs outside pure Nat induction inequalities.
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "∣") || strings.Contains(stmt, "%") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "noetherSum") ||
		strings.Contains(stmt, "noetherFib") || strings.Contains(stmt, "noetherChoose") ||
		strings.Contains(stmt, "Nat.gcd") || strings.Contains(stmt, " if ") ||
		strings.Contains(stmt, "(if ") {
		return "", false
	}

	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) == 0 || len(order) > 4 {
		return "", false
	}
	varSet := make(map[string]bool, len(order))
	for _, v := range order {
		p.vars[v] = true
		varSet[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	goal, ok := parseInductGoal(order, body)
	if !ok {
		return "", false
	}

	// Only claim statements that genuinely involve variable-exponent powers or noetherFact.
	if !hasVarExpOrFact(goal.lo, varSet) && !hasVarExpOrFact(goal.hi, varSet) {
		return "", false
	}

	// Engine 4: Factorial (`noetherFact`) inequalities.
	if containsNoetherFact(goal.lo) || containsNoetherFact(goal.hi) {
		if proof, ok := synthFactInequality(goal); ok {
			return proof, true
		}
		return "", false
	}

	// Engine 1: Threshold & unconditional univariate polynomial vs constant-base exponential.
	if len(order) == 1 {
		if proof, ok := synthPolyVsConstExp(goal); ok {
			return proof, true
		}
	}

	// Engine 2: Generalized parametric Bernoulli inequalities (`P(n, x) ≤/< C * M(x) ^ (a*n + d)`).
	if len(order) == 2 {
		if proof, ok := synthParametricBernoulli(goal); ok {
			return proof, true
		}
	}

	// Engine 3: Power-monotonicity, base/exponent comparison, constant-base exp comparison,
	// and parametric base lifting.
	if proof, ok := synthPowerMonotonicity(goal); ok {
		return proof, true
	}

	return "", false
}

// ============================================================================
// Parsed Goal & Hypothesis Representation
// ============================================================================

type inductHyp struct {
	name string
	prop cmpProp
}

type inductGoal struct {
	vars        []string
	varSet      map[string]bool
	rawHypNames []string // top-level intro'd hypothesis names
	destrLines  []string // rcases lines to split top-level conjunction hypotheses
	hyps        []inductHyp
	allHypNames []string // every hypothesis identifier in scope (for `clear`)
	lo          arithNode
	hi          arithNode
	strict      bool // true for `<` / `>`, false for `≤` / `≥`
	varLB       map[string]int64
	usedNames   map[string]bool
}

func (g *inductGoal) fresh(base string) string {
	if !g.usedNames[base] {
		g.usedNames[base] = true
		return base
	}
	for i := 0; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !g.usedNames[cand] {
			g.usedNames[cand] = true
			return cand
		}
	}
}

func (g *inductGoal) emitIntro(sb *strings.Builder) {
	introParts := append([]string{}, g.vars...)
	introParts = append(introParts, g.rawHypNames...)
	fmt.Fprintf(sb, "intro %s\n", strings.Join(introParts, " "))
	for _, ln := range g.destrLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
}

func parseInductGoal(order []string, body propNode) (*inductGoal, bool) {
	g := &inductGoal{
		vars:      order,
		varSet:    make(map[string]bool, len(order)),
		varLB:     make(map[string]int64, len(order)),
		usedNames: make(map[string]bool, len(order)+16),
	}
	for _, v := range order {
		g.varSet[v] = true
		g.usedNames[v] = true
		g.varLB[v] = 0
	}

	var rawHyps []propNode
	cur := body
	for {
		imp, ok := cur.(binProp)
		if !ok || imp.op != tokArrow {
			break
		}
		rawHyps = append(rawHyps, imp.left)
		cur = imp.right
	}

	cmp, ok := cur.(cmpProp)
	if !ok {
		return nil, false
	}
	switch cmp.op {
	case tokLt:
		g.lo, g.hi, g.strict = cmp.left, cmp.right, true
	case tokLe:
		g.lo, g.hi, g.strict = cmp.left, cmp.right, false
	case tokGt:
		g.lo, g.hi, g.strict = cmp.right, cmp.left, true
	case tokGe:
		g.lo, g.hi, g.strict = cmp.right, cmp.left, false
	default:
		return nil, false
	}

	// Assign names to top-level hypotheses and destructure any conjunctions.
	var flattenAnd func(node propNode) (pattern string, leaves []inductHyp, ok bool)
	flattenAnd = func(node propNode) (string, []inductHyp, bool) {
		switch n := node.(type) {
		case cmpProp:
			nm := g.fresh("_h")
			return nm, []inductHyp{{name: nm, prop: n}}, true
		case binProp:
			if n.op != tokAnd {
				return "", nil, false
			}
			pl, ll, okL := flattenAnd(n.left)
			pr, lr, okR := flattenAnd(n.right)
			if !okL || !okR {
				return "", nil, false
			}
			return fmt.Sprintf("⟨%s, %s⟩", pl, pr), append(ll, lr...), true
		default:
			return "", nil, false
		}
	}

	for _, rh := range rawHyps {
		if cp, isCmp := rh.(cmpProp); isCmp {
			nm := g.fresh("_h")
			g.rawHypNames = append(g.rawHypNames, nm)
			g.allHypNames = append(g.allHypNames, nm)
			g.hyps = append(g.hyps, inductHyp{name: nm, prop: cp})
			continue
		}
		if bp, isBin := rh.(binProp); isBin && bp.op == tokAnd {
			topNm := g.fresh("_h")
			pat, leaves, okF := flattenAnd(rh)
			if !okF {
				return nil, false
			}
			g.rawHypNames = append(g.rawHypNames, topNm)
			g.destrLines = append(g.destrLines, fmt.Sprintf("rcases %s with %s", topNm, pat))
			for _, lf := range leaves {
				g.allHypNames = append(g.allHypNames, lf.name)
				g.hyps = append(g.hyps, lf)
			}
			continue
		}
		// Unknown hypothesis shape: still intro it so we don't choke if unused,
		// without extracting any bogus lower bounds from it.
		topNm := g.fresh("_h")
		g.rawHypNames = append(g.rawHypNames, topNm)
		g.allHypNames = append(g.allHypNames, topNm)
	}

	g.computeVarLowerBounds()
	return g, true
}

func (g *inductGoal) computeVarLowerBounds() {
	for iter := 0; iter < len(g.vars)+3; iter++ {
		changed := false
		for _, h := range g.hyps {
			switch h.prop.op {
			case tokLe:
				if vr, ok := h.prop.right.(varRef); ok {
					lb := evalMinNat(h.prop.left, g.varLB)
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
			case tokGe:
				if vr, ok := h.prop.left.(varRef); ok {
					lb := evalMinNat(h.prop.right, g.varLB)
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
			case tokLt:
				if vr, ok := h.prop.right.(varRef); ok {
					lb := evalMinNat(h.prop.left, g.varLB) + 1
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
			case tokGt:
				if vr, ok := h.prop.left.(varRef); ok {
					lb := evalMinNat(h.prop.right, g.varLB) + 1
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
			case tokEq:
				if vr, ok := h.prop.left.(varRef); ok {
					lb := evalMinNat(h.prop.right, g.varLB)
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
				if vr, ok := h.prop.right.(varRef); ok {
					lb := evalMinNat(h.prop.left, g.varLB)
					if lb > g.varLB[vr.name] {
						g.varLB[vr.name] = lb
						changed = true
					}
				}
			case tokNeq:
				if vr, ok := h.prop.left.(varRef); ok {
					if il, okI := h.prop.right.(intLit); okI && il.val.Sign() == 0 && g.varLB[vr.name] < 1 {
						g.varLB[vr.name] = 1
						changed = true
					}
				}
				if vr, ok := h.prop.right.(varRef); ok {
					if il, okI := h.prop.left.(intLit); okI && il.val.Sign() == 0 && g.varLB[vr.name] < 1 {
						g.varLB[vr.name] = 1
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}
}

// ============================================================================
// AST Utilities: Inspection, Rendering, Exact Evaluation, Polynomial Lifting
// ============================================================================

func nodeMentionsAnyVar(node arithNode, vars map[string]bool) bool {
	switch n := node.(type) {
	case intLit:
		return false
	case varRef:
		return vars[n.name]
	case binArith:
		return nodeMentionsAnyVar(n.left, vars) || nodeMentionsAnyVar(n.right, vars)
	case callArith:
		for _, a := range n.args {
			if nodeMentionsAnyVar(a, vars) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func nodeMentionsVar(node arithNode, v string) bool {
	switch n := node.(type) {
	case varRef:
		return n.name == v
	case binArith:
		return nodeMentionsVar(n.left, v) || nodeMentionsVar(n.right, v)
	case callArith:
		for _, a := range n.args {
			if nodeMentionsVar(a, v) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func hasVarExpOrFact(node arithNode, vars map[string]bool) bool {
	switch n := node.(type) {
	case binArith:
		if n.op == tokCaret && nodeMentionsAnyVar(n.right, vars) {
			return true
		}
		return hasVarExpOrFact(n.left, vars) || hasVarExpOrFact(n.right, vars)
	case callArith:
		if n.fn == "noetherFact" {
			return true
		}
		for _, a := range n.args {
			if hasVarExpOrFact(a, vars) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func containsNoetherFact(node arithNode) bool {
	switch n := node.(type) {
	case binArith:
		return containsNoetherFact(n.left) || containsNoetherFact(n.right)
	case callArith:
		if n.fn == "noetherFact" {
			return true
		}
		for _, a := range n.args {
			if containsNoetherFact(a) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func evalMinNat(node arithNode, varLB map[string]int64) int64 {
	const capVal = int64(1_000_000_000)
	clamp := func(x int64) int64 {
		if x < 0 {
			return 0
		}
		if x > capVal {
			return capVal
		}
		return x
	}
	switch n := node.(type) {
	case intLit:
		if !n.val.IsInt64() {
			return capVal
		}
		return clamp(n.val.Int64())
	case varRef:
		return clamp(varLB[n.name])
	case binArith:
		l := evalMinNat(n.left, varLB)
		r := evalMinNat(n.right, varLB)
		switch n.op {
		case tokPlus:
			return clamp(l + r)
		case tokStar:
			if l == 0 || r == 0 {
				return 0
			}
			if l > capVal/r {
				return capVal
			}
			return clamp(l * r)
		case tokCaret:
			if il, ok := n.right.(intLit); ok && il.val.Sign() == 0 {
				return 1
			}
			if l >= 1 {
				if l == 1 || r == 0 {
					return 1
				}
				res := int64(1)
				for i := int64(0); i < r && i < 30; i++ {
					if res > capVal/l {
						return capVal
					}
					res *= l
				}
				return clamp(res)
			}
			return 0
		default:
			return 0
		}
	case callArith:
		if n.fn == "noetherFact" {
			return 1
		}
		return 0
	default:
		return 0
	}
}

// renderInductArith renders a Nat arithNode with variable substitutions and
// optional replacement of `(subVar - c)` subtraction nodes (keyed by constant `c`).
func renderInductArith(node arithNode, varMap map[string]string, subVar string, subRepl map[int64]string) string {
	switch n := node.(type) {
	case intLit:
		return n.val.String()
	case varRef:
		if rep, ok := varMap[n.name]; ok {
			return rep
		}
		return n.name
	case binArith:
		if n.op == tokMinus && subRepl != nil {
			if vr, okV := n.left.(varRef); okV && vr.name == subVar {
				if il, okC := n.right.(intLit); okC && il.val.IsInt64() {
					if rep, exists := subRepl[il.val.Int64()]; exists {
						return rep
					}
				}
			}
		}
		l := renderInductArith(n.left, varMap, subVar, subRepl)
		r := renderInductArith(n.right, varMap, subVar, subRepl)
		var op string
		switch n.op {
		case tokPlus:
			op = "+"
		case tokMinus:
			op = "-"
		case tokStar:
			op = "*"
		case tokCaret:
			op = "^"
		default:
			return ""
		}
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	case callArith:
		args := make([]string, len(n.args))
		for i, a := range n.args {
			ar := renderInductArith(a, varMap, subVar, subRepl)
			if !strings.HasPrefix(ar, "(") {
				ar = "(" + ar + ")"
			}
			args[i] = ar
		}
		return fmt.Sprintf("(%s %s)", n.fn, strings.Join(args, " "))
	default:
		return ""
	}
}

func arithCanonKey(node arithNode) string {
	return renderInductArith(node, nil, "", nil)
}

func evalNatArithExact(node arithNode, env map[string]*big.Int) (*big.Int, bool) {
	switch n := node.(type) {
	case intLit:
		if n.val.Sign() < 0 {
			return nil, false
		}
		return new(big.Int).Set(n.val), true
	case varRef:
		v, ok := env[n.name]
		if !ok || v.Sign() < 0 {
			return nil, false
		}
		return new(big.Int).Set(v), true
	case binArith:
		lv, okL := evalNatArithExact(n.left, env)
		rv, okR := evalNatArithExact(n.right, env)
		if !okL || !okR {
			return nil, false
		}
		switch n.op {
		case tokPlus:
			return new(big.Int).Add(lv, rv), true
		case tokMinus:
			if lv.Cmp(rv) <= 0 {
				return big.NewInt(0), true
			}
			return new(big.Int).Sub(lv, rv), true
		case tokStar:
			return new(big.Int).Mul(lv, rv), true
		case tokCaret:
			if rv.Sign() == 0 {
				return big.NewInt(1), true
			}
			if lv.Cmp(big.NewInt(1)) <= 0 {
				return new(big.Int).Exp(lv, rv, nil), true
			}
			if !rv.IsInt64() || rv.Int64() > 256 {
				return nil, false
			}
			if int64(lv.BitLen())*rv.Int64() > 4096 {
				return nil, false
			}
			return new(big.Int).Exp(lv, rv, nil), true
		default:
			return nil, false
		}
	case callArith:
		if n.fn != "noetherFact" || len(n.args) != 1 {
			return nil, false
		}
		av, ok := evalNatArithExact(n.args[0], env)
		if !ok || !av.IsInt64() || av.Int64() < 0 || av.Int64() > 40 {
			return nil, false
		}
		return evalNoetherFact(av.Int64()), true
	default:
		return nil, false
	}
}

// natPolyWithFallSubs converts a Nat arithNode over `vars` into a *ratPoly,
// optionally allowing falling-factorial subtractions `(subVar - c)` with constant
// c >= 1. The returned slice `subConsts` lists all distinct positive constants `c`
// encountered in `(subVar - c)` (sorted ascending). The polynomial evaluates
// accurately for all `subVar >= max(subConsts)`.
func natPolyWithFallSubs(node arithNode, vars []string, subVar string, maxDeg int) (*ratPoly, []int64, bool) {
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	seenSubs := make(map[int64]bool)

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
				if subVar == "" {
					return nil, false
				}
				vr, okV := n.left.(varRef)
				il, okC := n.right.(intLit)
				if !okV || vr.name != subVar || !okC || !il.val.IsInt64() {
					return nil, false
				}
				c := il.val.Int64()
				if c < 1 || c > 12 {
					return nil, false
				}
				seenSubs[c] = true
				idx, ok := varIdx[subVar]
				if !ok {
					return nil, false
				}
				out := newRatPoly(vars)
				exps := make([]int, len(vars))
				exps[idx] = 1
				out.setExp(exps, big.NewRat(1, 1))
				out.addExp(make([]int, len(vars)), big.NewRat(-c, 1))
				return out, true
			case tokStar:
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				prod := l.mul(r)
				if prod.totalDegree() > maxDeg {
					return nil, false
				}
				return prod, true
			case tokCaret:
				el, okE := n.right.(intLit)
				if !okE || !el.val.IsInt64() {
					return nil, false
				}
				exp := int(el.val.Int64())
				if exp < 0 || exp > maxDeg {
					return nil, false
				}
				base, okB := conv(n.left)
				if !okB {
					return nil, false
				}
				if base.totalDegree()*exp > maxDeg {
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

	poly, ok := conv(node)
	if !ok {
		return nil, nil, false
	}
	subs := make([]int64, 0, len(seenSubs))
	for c := range seenSubs {
		subs = append(subs, c)
	}
	sort.Slice(subs, func(i, j int) bool { return subs[i] < subs[j] })
	return poly, subs, true
}

// evalPolyAtConstVar evaluates `node` (with exact Nat saturating subtraction on
// concrete `n = m`) into a univariate *ratPoly over `[otherVar]`.
func evalPolyAtConstVar(node arithNode, fixedVar string, m int64, otherVar string, maxDeg int) (*ratPoly, bool) {
	vars := []string{otherVar}
	var conv func(a arithNode) (*ratPoly, bool)
	conv = func(a arithNode) (*ratPoly, bool) {
		switch n := a.(type) {
		case intLit:
			if n.val.Sign() < 0 {
				return nil, false
			}
			return newRatPolyConst(vars, new(big.Rat).SetInt(n.val)), true
		case varRef:
			if n.name == fixedVar {
				return newRatPolyConst(vars, big.NewRat(m, 1)), true
			}
			if n.name == otherVar {
				out := newRatPoly(vars)
				out.setExp([]int{1}, big.NewRat(1, 1))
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
			case tokMinus:
				vr, okV := n.left.(varRef)
				il, okC := n.right.(intLit)
				if !okV || vr.name != fixedVar || !okC || !il.val.IsInt64() {
					return nil, false
				}
				diff := m - il.val.Int64()
				if diff < 0 {
					diff = 0
				}
				return newRatPolyConst(vars, big.NewRat(diff, 1)), true
			case tokStar:
				l, okL := conv(n.left)
				r, okR := conv(n.right)
				if !okL || !okR {
					return nil, false
				}
				prod := l.mul(r)
				if prod.totalDegree() > maxDeg {
					return nil, false
				}
				return prod, true
			case tokCaret:
				el, okE := n.right.(intLit)
				if !okE || !el.val.IsInt64() {
					return nil, false
				}
				exp := int(el.val.Int64())
				if exp < 0 || exp > maxDeg {
					return nil, false
				}
				base, okB := conv(n.left)
				if !okB || base.totalDegree()*exp > maxDeg {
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

// formatNonnegNatPoly formats a ratPoly whose coefficients are all nonnegative
// integers into a pure Nat Lean expression using only literals, vars, `+`, and `*`.
func formatNonnegNatPoly(p *ratPoly) string {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "0"
	}
	nv := len(p.vars)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		c := p.terms[k]
		coeff := new(big.Int).Set(c.Num())
		exps := parseMonoKey(k, nv)
		var factors []string
		for i, e := range exps {
			for j := 0; j < e; j++ {
				factors = append(factors, p.vars[i])
			}
		}
		if len(factors) == 0 {
			parts = append(parts, coeff.String())
			continue
		}
		monom := factors[0]
		if len(factors) > 1 {
			monom = "(" + strings.Join(factors, " * ") + ")"
		}
		if coeff.Cmp(big.NewInt(1)) == 0 {
			parts = append(parts, monom)
		} else {
			parts = append(parts, fmt.Sprintf("(%s * %s)", coeff.String(), monom))
		}
	}
	return strings.Join(parts, " + ")
}

// ============================================================================
// Pattern Matchers for Affine Exponents, Constant-Base Exponentials,
// Parametric-Base Exponentials, and Factorials
// ============================================================================

// matchAffineInVar checks whether node is an exact nonnegative affine function
// `scale * v + offset` (with scale >= 1, offset >= 0).
func matchAffineInVar(node arithNode, v string) (scale, offset int64, ok bool) {
	p, subs, okP := natPolyWithFallSubs(node, []string{v}, "", 1)
	if !okP || len(subs) > 0 || p.totalDegree() != 1 {
		return 0, 0, false
	}
	c1 := p.terms["1"]
	if c1 == nil || !c1.IsInt() || c1.Sign() <= 0 || !c1.Num().IsInt64() {
		return 0, 0, false
	}
	scale = c1.Num().Int64()
	if c0 := p.terms["0"]; c0 != nil {
		if !c0.IsInt() || c0.Sign() < 0 || !c0.Num().IsInt64() {
			return 0, 0, false
		}
		offset = c0.Num().Int64()
	}
	return scale, offset, true
}

type constBaseExp struct {
	coeff   *big.Int
	base    *big.Int
	expNode arithNode
	scale   int64
	offset  int64
	stepMul *big.Int // base ^ scale
}

// matchConstBaseExp matches `coeff * base ^ (scale * v + offset)` (with arbitrary
// multiplication nesting/commutation) where coeff >= 1, base >= 2, scale >= 1, offset >= 0.
func matchConstBaseExp(node arithNode, v string) (constBaseExp, bool) {
	switch n := node.(type) {
	case binArith:
		if n.op == tokCaret {
			bl, okB := n.left.(intLit)
			if !okB || bl.val.Cmp(big.NewInt(2)) < 0 || !bl.val.IsInt64() {
				return constBaseExp{}, false
			}
			scale, offset, okA := matchAffineInVar(n.right, v)
			if !okA || scale > 8 || offset > 64 {
				return constBaseExp{}, false
			}
			stepMul := new(big.Int).Exp(bl.val, big.NewInt(scale), nil)
			if stepMul.BitLen() > 30 {
				return constBaseExp{}, false
			}
			return constBaseExp{
				coeff:   big.NewInt(1),
				base:    new(big.Int).Set(bl.val),
				expNode: n.right,
				scale:   scale,
				offset:  offset,
				stepMul: stepMul,
			}, true
		}
		if n.op == tokStar {
			if c, okC := evalNatArithExact(n.left, nil); okC && c.Sign() > 0 {
				if sub, okS := matchConstBaseExp(n.right, v); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
			if c, okC := evalNatArithExact(n.right, nil); okC && c.Sign() > 0 {
				if sub, okS := matchConstBaseExp(n.left, v); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
		}
	}
	return constBaseExp{}, false
}

type polyBaseExp struct {
	coeff    *big.Int
	baseNode arithNode
	basePoly *ratPoly // polynomial in [baseVar]
	expVar   string
	baseVar  string
	expNode  arithNode
	scale    int64
	offset   int64
}

// matchPolyBaseExp matches `coeff * M(baseVar) ^ (scale * expVar + offset)`
// over 2 variables `{v0, v1}`, automatically determining which variable is in
// the exponent (`expVar`) and which is in the base (`baseVar`).
func matchPolyBaseExp(node arithNode, vars []string) (polyBaseExp, bool) {
	if len(vars) != 2 {
		return polyBaseExp{}, false
	}
	var matchPow func(a arithNode) (polyBaseExp, bool)
	matchPow = func(a arithNode) (polyBaseExp, bool) {
		ba, ok := a.(binArith)
		if !ok {
			return polyBaseExp{}, false
		}
		if ba.op == tokCaret {
			for idx := 0; idx < 2; idx++ {
				ev := vars[idx]
				bv := vars[1-idx]
				scale, offset, okA := matchAffineInVar(ba.right, ev)
				if !okA || scale > 4 || offset > 8 {
					continue
				}
				if nodeMentionsVar(ba.left, ev) {
					continue
				}
				bp, subs, okB := natPolyWithFallSubs(ba.left, []string{bv}, "", 4)
				if !okB || len(subs) > 0 || !isIntPolyAllNonneg(bp) {
					continue
				}
				// Require constant term >= 1 so base is >= 1 for all Nat baseVar.
				c0 := bp.terms["0"]
				if c0 == nil || c0.Sign() <= 0 {
					continue
				}
				// Require base to actually mention baseVar (otherwise it's a constant base).
				if !nodeMentionsVar(ba.left, bv) {
					continue
				}
				return polyBaseExp{
					coeff:    big.NewInt(1),
					baseNode: ba.left,
					basePoly: bp,
					expVar:   ev,
					baseVar:  bv,
					expNode:  ba.right,
					scale:    scale,
					offset:   offset,
				}, true
			}
			return polyBaseExp{}, false
		}
		if ba.op == tokStar {
			if c, okC := evalNatArithExact(ba.left, nil); okC && c.Sign() > 0 {
				if sub, okS := matchPow(ba.right); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
			if c, okC := evalNatArithExact(ba.right, nil); okC && c.Sign() > 0 {
				if sub, okS := matchPow(ba.left); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
		}
		return polyBaseExp{}, false
	}
	return matchPow(node)
}

type factTerm struct {
	coeff   *big.Int
	argNode arithNode
	offset  int64 // argNode == n + offset (scale == 1)
}

func matchFactTerm(node arithNode, v string) (factTerm, bool) {
	switch n := node.(type) {
	case callArith:
		if n.fn != "noetherFact" || len(n.args) != 1 {
			return factTerm{}, false
		}
		scale, offset, ok := matchAffineInVar(n.args[0], v)
		if !ok || scale != 1 || offset < 0 || offset > 20 {
			return factTerm{}, false
		}
		return factTerm{
			coeff:   big.NewInt(1),
			argNode: n.args[0],
			offset:  offset,
		}, true
	case binArith:
		if n.op == tokStar {
			if c, okC := evalNatArithExact(n.left, nil); okC && c.Sign() > 0 {
				if sub, okS := matchFactTerm(n.right, v); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
			if c, okC := evalNatArithExact(n.right, nil); okC && c.Sign() > 0 {
				if sub, okS := matchFactTerm(n.left, v); okS {
					sub.coeff = new(big.Int).Mul(sub.coeff, c)
					return sub, true
				}
			}
		}
	}
	return factTerm{}, false
}

// ============================================================================
// Shared Helpers for Shifted Polynomial Steps and Exponential Unfolding
// ============================================================================

// emitConstExpStep emits `_hpow : <hiNext> = <B> * <hiCur>` for a constant-base
// exponential `coeff * base ^ (scale * n + offset)`.
func emitConstExpStep(sb *strings.Builder, indent string, exp constBaseExp, fullNode arithNode, v, nCur, nNext, hpowName string, fresh func(string) string) {
	eCur := renderInductArith(fullNode, map[string]string{v: nCur}, "", nil)
	eNext := renderInductArith(fullNode, map[string]string{v: nNext}, "", nil)
	expCur := renderInductArith(exp.expNode, map[string]string{v: nCur}, "", nil)
	expNext := renderInductArith(exp.expNode, map[string]string{v: nNext}, "", nil)

	hexp := fresh("_hexp")
	hB := fresh("_hB")
	fmt.Fprintf(sb, "%shave %s : %s = %s + %d := by omega\n", indent, hexp, expNext, expCur, exp.scale)
	fmt.Fprintf(sb, "%shave %s : %s ^ %d = %s := by decide\n", indent, hB, exp.base.String(), exp.scale, exp.stepMul.String())
	fmt.Fprintf(sb, "%shave %s : %s = %s * %s := by\n", indent, hpowName, eNext, exp.stepMul.String(), eCur)
	fmt.Fprintf(sb, "%s  rw [%s, Nat.pow_add, %s]\n", indent, hexp, hB)
	fmt.Fprintf(sb, "%s  try grind\n", indent)
}

// emitClearLine emits `clear <names>` if names is non-empty.
func emitClearLine(sb *strings.Builder, indent string, names []string) {
	if len(names) == 0 {
		return
	}
	fmt.Fprintf(sb, "%sclear %s\n", indent, strings.Join(names, " "))
}

// emitPeelDecide emits finite case checks `n = K, K+1, ..., K_step-1` closed by `decide`.
func emitPeelDecide(sb *strings.Builder, indent, v string, K, kStep int64, fresh func(string) string) {
	count := kStep - K
	if count == 1 {
		heq := fresh("_heq")
		fmt.Fprintf(sb, "%shave %s : %s = %d := by omega\n", indent, heq, v, K)
		fmt.Fprintf(sb, "%ssubst %s\n", indent, heq)
		fmt.Fprintf(sb, "%sdecide\n", indent)
		return
	}
	hcases := fresh("_hcases")
	disj := make([]string, 0, count)
	rfls := make([]string, 0, count)
	for m := K; m < kStep; m++ {
		disj = append(disj, fmt.Sprintf("%s = %d", v, m))
		rfls = append(rfls, "rfl")
	}
	fmt.Fprintf(sb, "%shave %s : %s := by omega\n", indent, hcases, strings.Join(disj, " ∨ "))
	fmt.Fprintf(sb, "%srcases %s with %s <;> decide\n", indent, hcases, strings.Join(rfls, " | "))
}

// emitSubRewrites emits exact Nat subtraction rewrites `(K_step + _j) - c = ...`
// and `(K_step + (_j + 1)) - c = ...`, returning the rewrite hyp names and the
// replacement maps for rendering subtraction-free expressions.
func emitSubRewrites(sb *strings.Builder, indent string, subConsts []int64, kStep int64, jVar string, fresh func(string) string) (rwNames []string, curRepl, nextRepl map[int64]string) {
	if len(subConsts) == 0 {
		return nil, nil, nil
	}
	curRepl = make(map[int64]string, len(subConsts))
	nextRepl = make(map[int64]string, len(subConsts))
	for _, c := range subConsts {
		rem := kStep - c
		var rCur, rNext string
		if rem == 0 {
			rCur = jVar
			rNext = fmt.Sprintf("(%s + 1)", jVar)
		} else {
			rCur = fmt.Sprintf("(%d + %s)", rem, jVar)
			rNext = fmt.Sprintf("(%d + (%s + 1))", rem, jVar)
		}
		curRepl[c] = rCur
		nextRepl[c] = rNext
		hCur := fresh("_hsub")
		hNext := fresh("_hsub")
		fmt.Fprintf(sb, "%shave %s : (%d + %s) - %d = %s := by omega\n", indent, hCur, kStep, jVar, c, rCur)
		fmt.Fprintf(sb, "%shave %s : (%d + (%s + 1)) - %d = %s := by omega\n", indent, hNext, kStep, jVar, c, rNext)
		rwNames = append(rwNames, hCur, hNext)
	}
	return rwNames, curRepl, nextRepl
}

// ============================================================================
// Engine 1: Threshold & Unconditional Poly vs Constant-Base Exponential
// ============================================================================

type polyExpPlan struct {
	v         string
	exp       constBaseExp
	subConsts []int64
	K         int64
	kStep     int64
	diffShift *ratPoly // nonnegative poly in [_j]
}

func planPolyVsConstExp(lo, hi arithNode, v string, K int64, strict bool) (*polyExpPlan, bool) {
	exp, okE := matchConstBaseExp(hi, v)
	if !okE {
		return nil, false
	}
	pLo, subConsts, okP := natPolyWithFallSubs(lo, []string{v}, v, 8)
	if !okP {
		return nil, false
	}

	// Compute step polynomial D(n):
	//   strict:    B * (P(n) + 1) - (P(n + 1) + 1)
	//   nonstrict: B * P(n) - P(n + 1)
	vPoly := newRatPoly([]string{v})
	vPoly.setExp([]int{1}, big.NewRat(1, 1))
	onePoly := newRatPolyConst([]string{v}, big.NewRat(1, 1))
	vPlusOne := vPoly.add(onePoly)
	pNext := substituteRatPoly(pLo, []string{v}, []*ratPoly{vPlusOne})
	bPoly := newRatPolyConst([]string{v}, new(big.Rat).SetInt(exp.stepMul))

	var stepPoly *ratPoly
	if strict {
		stepPoly = bPoly.mul(pLo.add(onePoly)).sub(pNext.add(onePoly))
	} else {
		stepPoly = bPoly.mul(pLo).sub(pNext)
	}

	minStart := K
	if len(subConsts) > 0 && subConsts[len(subConsts)-1] > minStart {
		minStart = subConsts[len(subConsts)-1]
	}

	// Find smallest kStep >= minStart where stepPoly(kStep + k) has all nonnegative coeffs.
	kStep := int64(-1)
	var diffShift *ratPoly
	jVarPoly := newRatPoly([]string{"_j"})
	jVarPoly.setExp([]int{1}, big.NewRat(1, 1))

	maxSearch := minStart + 40
	if maxSearch > 64 {
		maxSearch = 64
	}
	for m := minStart; m <= maxSearch; m++ {
		if m-K > 32 {
			break
		}
		shift := jVarPoly.add(newRatPolyConst([]string{"_j"}, big.NewRat(m, 1)))
		cand := substituteRatPoly(stepPoly, []string{"_j"}, []*ratPoly{shift})
		if isIntPolyAllNonneg(cand) {
			kStep = m
			diffShift = cand
			break
		}
	}
	if kStep < 0 {
		return nil, false
	}

	// Guard against oversized concrete base powers in Lean `decide`.
	if exp.scale*kStep+exp.offset > 64 {
		return nil, false
	}

	// Exact soundness check across all base values n ∈ [K, kStep].
	env := map[string]*big.Int{v: new(big.Int)}
	for m := K; m <= kStep; m++ {
		env[v].SetInt64(m)
		lv, okL := evalNatArithExact(lo, env)
		rv, okR := evalNatArithExact(hi, env)
		if !okL || !okR {
			return nil, false
		}
		cmp := lv.Cmp(rv)
		if strict {
			if cmp >= 0 {
				return nil, false
			}
		} else {
			if cmp > 0 {
				return nil, false
			}
		}
	}

	return &polyExpPlan{
		v:         v,
		exp:       exp,
		subConsts: subConsts,
		K:         K,
		kStep:     kStep,
		diffShift: diffShift,
	}, true
}

func emitPolyConstExpInduct(sb *strings.Builder, ind string, lo, hi arithNode, strict bool, plan *polyExpPlan, indVar string, shifted bool, fresh func(string) string) {
	v := plan.v
	jVar := fresh("_j")
	ihVar := fresh("_ih")
	var nCur, nNext string
	if shifted {
		nCur = fmt.Sprintf("(%d + %s)", plan.kStep, jVar)
		nNext = fmt.Sprintf("(%d + (%s + 1))", plan.kStep, jVar)
	} else {
		nCur = jVar
		nNext = fmt.Sprintf("(%s + 1)", jVar)
	}

	fmt.Fprintf(sb, "%sinduction %s with\n", ind, indVar)
	fmt.Fprintf(sb, "%s| zero => decide\n", ind)
	fmt.Fprintf(sb, "%s| succ %s %s =>\n", ind, jVar, ihVar)

	stepInd := ind + "  "
	hpow := fresh("_hpow")
	emitConstExpStep(sb, stepInd, plan.exp, hi, v, nCur, nNext, hpow, fresh)

	diffNamed := newRatPoly([]string{jVar})
	for k, c := range plan.diffShift.terms {
		diffNamed.terms[k] = new(big.Rat).Set(c)
	}
	diffStr := formatNonnegNatPoly(diffNamed)

	rwNames, curRepl, nextRepl := emitSubRewrites(sb, stepInd, plan.subConsts, plan.kStep, jVar, fresh)

	loCur := renderInductArith(lo, map[string]string{v: nCur}, "", nil)
	loNext := renderInductArith(lo, map[string]string{v: nNext}, "", nil)
	loCurNoSub := renderInductArith(lo, map[string]string{v: nCur}, v, curRepl)
	loNextNoSub := renderInductArith(lo, map[string]string{v: nNext}, v, nextRepl)

	var stepLo, stepHi, stepLoNS, stepHiNS string
	if strict {
		stepLo = fmt.Sprintf("(%s + 1)", loNext)
		stepHi = fmt.Sprintf("(%s * (%s + 1))", plan.exp.stepMul.String(), loCur)
		stepLoNS = fmt.Sprintf("(%s + 1)", loNextNoSub)
		stepHiNS = fmt.Sprintf("(%s * (%s + 1))", plan.exp.stepMul.String(), loCurNoSub)
	} else {
		stepLo = loNext
		stepHi = fmt.Sprintf("(%s * %s)", plan.exp.stepMul.String(), loCur)
		stepLoNS = loNextNoSub
		stepHiNS = fmt.Sprintf("(%s * %s)", plan.exp.stepMul.String(), loCurNoSub)
	}

	hstep := fresh("_hstep")
	hid := fresh("_hid")
	hnat := fresh("_hnat")
	fmt.Fprintf(sb, "%shave %s : %s ≤ %s := by\n", stepInd, hstep, stepLo, stepHi)
	if len(rwNames) > 0 {
		fmt.Fprintf(sb, "%s  simp only [%s]\n", stepInd, strings.Join(rwNames, ", "))
	}
	fmt.Fprintf(sb, "%s  have %s : ((%s : Nat) : Int) = (((%s + (%s)) : Nat) : Int) := by grind\n",
		stepInd, hid, stepHiNS, stepLoNS, diffStr)
	fmt.Fprintf(sb, "%s  have %s := Int.ofNat.inj %s\n", stepInd, hnat, hid)
	fmt.Fprintf(sb, "%s  omega\n", stepInd)
	fmt.Fprintf(sb, "%somega\n", stepInd)
}

func emitPolyVsConstExpBody(sb *strings.Builder, indent string, lo, hi arithNode, strict bool, plan *polyExpPlan, clearHyps []string, fresh func(string) string) {
	v := plan.v
	if plan.kStep == 0 {
		emitClearLine(sb, indent, clearHyps)
		emitPolyConstExpInduct(sb, indent, lo, hi, strict, plan, v, false, fresh)
		return
	}

	if plan.kStep == plan.K {
		hk := fresh("_hk")
		kVar := fresh("_k")
		fmt.Fprintf(sb, "%shave %s : %d ≤ %s := by omega\n", indent, hk, plan.kStep, v)
		fmt.Fprintf(sb, "%sobtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", indent, kVar, hk)
		toClear := append([]string{hk}, clearHyps...)
		emitClearLine(sb, indent, toClear)
		emitPolyConstExpInduct(sb, indent, lo, hi, strict, plan, kVar, true, fresh)
		return
	}

	// kStep > K: peel K .. kStep-1 and run shifted induction from kStep.
	hlt := fresh("_hlt")
	hge := fresh("_hge")
	kVar := fresh("_k")
	fmt.Fprintf(sb, "%srcases Nat.lt_or_ge %s %d with %s | %s\n", indent, v, plan.kStep, hlt, hge)
	fmt.Fprintf(sb, "%s· ", indent)
	var peelBuf strings.Builder
	emitPeelDecide(&peelBuf, indent+"  ", v, plan.K, plan.kStep, fresh)
	sb.WriteString(strings.TrimLeft(peelBuf.String(), " "))
	fmt.Fprintf(sb, "%s· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", indent, kVar, hge)
	toClear := append([]string{hge}, clearHyps...)
	emitClearLine(sb, indent+"  ", toClear)
	emitPolyConstExpInduct(sb, indent+"  ", lo, hi, strict, plan, kVar, true, fresh)
}

func synthPolyVsConstExp(g *inductGoal) (string, bool) {
	v := g.vars[0]
	K := g.varLB[v]
	plan, ok := planPolyVsConstExp(g.lo, g.hi, v, K, g.strict)
	if !ok {
		return "", false
	}

	var sb strings.Builder
	g.emitIntro(&sb)
	emitPolyVsConstExpBody(&sb, "", g.lo, g.hi, g.strict, plan, g.allHypNames, g.fresh)
	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 2: Generalized Parametric Bernoulli Inequalities
// ============================================================================

func synthParametricBernoulli(g *inductGoal) (string, bool) {
	pexp, ok := matchPolyBaseExp(g.hi, g.vars)
	if !ok {
		return "", false
	}
	ev := pexp.expVar
	bv := pexp.baseVar
	K := g.varLB[ev]

	pLo, subConsts, okP := natPolyWithFallSubs(g.lo, []string{ev, bv}, ev, 6)
	if !okP {
		return "", false
	}

	// Lift M(bv)^scale into polynomial over [ev, bv].
	mStep := newRatPolyConst([]string{ev, bv}, big.NewRat(1, 1))
	mIn2 := newRatPoly([]string{ev, bv})
	for k, c := range pexp.basePoly.terms {
		exps := parseMonoKey(k, 1)
		mIn2.setExp([]int{0, exps[0]}, c)
	}
	for i := int64(0); i < pexp.scale; i++ {
		mStep = mStep.mul(mIn2)
	}

	// Compute step polynomial D(ev, bv):
	//   strict:    (P(ev, bv) + 1) * M(bv)^scale - (P(ev+1, bv) + 1)
	//   nonstrict: P(ev, bv) * M(bv)^scale - P(ev+1, bv)
	evPoly := newRatPoly([]string{ev, bv})
	evPoly.setExp([]int{1, 0}, big.NewRat(1, 1))
	bvPoly := newRatPoly([]string{ev, bv})
	bvPoly.setExp([]int{0, 1}, big.NewRat(1, 1))
	onePoly := newRatPolyConst([]string{ev, bv}, big.NewRat(1, 1))
	pNext := substituteRatPoly(pLo, []string{ev, bv}, []*ratPoly{evPoly.add(onePoly), bvPoly})

	var stepPoly *ratPoly
	if g.strict {
		stepPoly = pLo.add(onePoly).mul(mStep).sub(pNext.add(onePoly))
	} else {
		stepPoly = pLo.mul(mStep).sub(pNext)
	}

	minStart := K
	if len(subConsts) > 0 && subConsts[len(subConsts)-1] > minStart {
		minStart = subConsts[len(subConsts)-1]
	}

	// Search smallest kStep >= minStart where stepPoly(kStep + k, bv) is all-nonneg.
	kStep := int64(-1)
	var diffShift *ratPoly
	jVar := g.fresh("_j")
	jPoly := newRatPoly([]string{jVar, bv})
	jPoly.setExp([]int{1, 0}, big.NewRat(1, 1))
	bvShiftPoly := newRatPoly([]string{jVar, bv})
	bvShiftPoly.setExp([]int{0, 1}, big.NewRat(1, 1))

	for m := minStart; m <= minStart+10 && m <= 12; m++ {
		if pexp.scale*m+pexp.offset > 8 {
			break
		}
		shift := jPoly.add(newRatPolyConst([]string{jVar, bv}, big.NewRat(m, 1)))
		cand := substituteRatPoly(stepPoly, []string{jVar, bv}, []*ratPoly{shift, bvShiftPoly})
		if isIntPolyAllNonneg(cand) {
			kStep = m
			diffShift = cand
			break
		}
	}
	if kStep < 0 {
		return "", false
	}

	// Verify ALL base cases m ∈ [K, kStep] as exact univariate polynomials in bv.
	baseDiffs := make(map[int64]*ratPoly, kStep-K+1)
	oneBV := newRatPolyConst([]string{bv}, big.NewRat(1, 1))
	for m := K; m <= kStep; m++ {
		loM, okL := evalPolyAtConstVar(g.lo, ev, m, bv, 12)
		if !okL {
			return "", false
		}
		expPow := pexp.scale*m + pexp.offset
		if expPow > 8 {
			return "", false
		}
		hiM := newRatPolyConst([]string{bv}, new(big.Rat).SetInt(pexp.coeff))
		for i := int64(0); i < expPow; i++ {
			hiM = hiM.mul(pexp.basePoly)
		}
		var bdiff *ratPoly
		if g.strict {
			bdiff = hiM.sub(loM.add(oneBV))
		} else {
			bdiff = hiM.sub(loM)
		}
		if !isIntPolyAllNonneg(bdiff) {
			return "", false
		}
		baseDiffs[m] = bdiff
	}

	// Emit Lean 4 proof.
	var sb strings.Builder
	g.emitIntro(&sb)

	emitBaseProof := func(dst *strings.Builder, ind string, m int64, evExpr string) {
		loStr := renderInductArith(g.lo, map[string]string{ev: evExpr}, "", nil)
		hiStr := renderInductArith(g.hi, map[string]string{ev: evExpr}, "", nil)
		bdiffStr := formatNonnegNatPoly(baseDiffs[m])
		hid := g.fresh("_hid")
		hnat := g.fresh("_hnat")
		loWithStrict := loStr
		if g.strict {
			loWithStrict = fmt.Sprintf("(%s + 1)", loStr)
		}
		fmt.Fprintf(dst, "%shave %s : ((%s : Nat) : Int) = (((%s + (%s)) : Nat) : Int) := by grind\n",
			ind, hid, hiStr, loWithStrict, bdiffStr)
		fmt.Fprintf(dst, "%shave %s := Int.ofNat.inj %s\n", ind, hnat, hid)
		fmt.Fprintf(dst, "%somega\n", ind)
	}

	stepFactorExpr := renderInductArith(pexp.baseNode, nil, "", nil)
	if pexp.scale > 1 {
		stepFactorExpr = fmt.Sprintf("(%s ^ %d)", stepFactorExpr, pexp.scale)
	}

	emitStepBlock := func(ind, ihVar, nCur, nNext string) {
		loCur := renderInductArith(g.lo, map[string]string{ev: nCur}, "", nil)
		loNext := renderInductArith(g.lo, map[string]string{ev: nNext}, "", nil)
		hiCur := renderInductArith(g.hi, map[string]string{ev: nCur}, "", nil)
		hiNext := renderInductArith(g.hi, map[string]string{ev: nNext}, "", nil)

		hmul := g.fresh("_hmul")
		hrhs := g.fresh("_hrhs")
		hexp := g.fresh("_hexp")
		expCur := renderInductArith(pexp.expNode, map[string]string{ev: nCur}, "", nil)
		expNext := renderInductArith(pexp.expNode, map[string]string{ev: nNext}, "", nil)

		if g.strict {
			hih := g.fresh("_hih")
			fmt.Fprintf(&sb, "%shave %s : %s + 1 ≤ %s := %s\n", ind, hih, loCur, hiCur, ihVar)
			fmt.Fprintf(&sb, "%shave %s : (%s + 1) * %s ≤ %s * %s := Nat.mul_le_mul_right %s %s\n",
				ind, hmul, loCur, stepFactorExpr, hiCur, stepFactorExpr, stepFactorExpr, hih)
		} else {
			fmt.Fprintf(&sb, "%shave %s : %s * %s ≤ %s * %s := Nat.mul_le_mul_right %s %s\n",
				ind, hmul, loCur, stepFactorExpr, hiCur, stepFactorExpr, stepFactorExpr, ihVar)
		}

		fmt.Fprintf(&sb, "%shave %s : %s = %s + %d := by omega\n", ind, hexp, expNext, expCur, pexp.scale)
		fmt.Fprintf(&sb, "%shave %s : %s = %s * %s := by\n", ind, hrhs, hiNext, hiCur, stepFactorExpr)
		if pexp.scale == 1 {
			fmt.Fprintf(&sb, "%s  rw [%s, Nat.pow_succ]\n", ind, hexp)
		} else {
			fmt.Fprintf(&sb, "%s  rw [%s, Nat.pow_add]\n", ind, hexp)
		}
		fmt.Fprintf(&sb, "%s  try grind\n", ind)

		rwNames, curRepl, nextRepl := emitSubRewrites(&sb, ind, subConsts, kStep, jVar, g.fresh)
		loCurNS := renderInductArith(g.lo, map[string]string{ev: nCur}, ev, curRepl)
		loNextNS := renderInductArith(g.lo, map[string]string{ev: nNext}, ev, nextRepl)
		diffStr := formatNonnegNatPoly(diffShift)

		var stepLo, stepHi, stepLoNS, stepHiNS string
		if g.strict {
			stepLo = fmt.Sprintf("(%s + 1)", loNext)
			stepHi = fmt.Sprintf("((%s + 1) * %s)", loCur, stepFactorExpr)
			stepLoNS = fmt.Sprintf("(%s + 1)", loNextNS)
			stepHiNS = fmt.Sprintf("((%s + 1) * %s)", loCurNS, stepFactorExpr)
		} else {
			stepLo = loNext
			stepHi = fmt.Sprintf("(%s * %s)", loCur, stepFactorExpr)
			stepLoNS = loNextNS
			stepHiNS = fmt.Sprintf("(%s * %s)", loCurNS, stepFactorExpr)
		}

		hstep := g.fresh("_hstep")
		hid := g.fresh("_hid")
		hnat := g.fresh("_hnat")
		fmt.Fprintf(&sb, "%shave %s : %s ≤ %s := by\n", ind, hstep, stepLo, stepHi)
		if len(rwNames) > 0 {
			fmt.Fprintf(&sb, "%s  simp only [%s]\n", ind, strings.Join(rwNames, ", "))
		}
		fmt.Fprintf(&sb, "%s  have %s : ((%s : Nat) : Int) = (((%s + (%s)) : Nat) : Int) := by grind\n",
			ind, hid, stepHiNS, stepLoNS, diffStr)
		fmt.Fprintf(&sb, "%s  have %s := Int.ofNat.inj %s\n", ind, hnat, hid)
		fmt.Fprintf(&sb, "%s  omega\n", ind)
		fmt.Fprintf(&sb, "%srw [%s]\n", ind, hrhs)
		fmt.Fprintf(&sb, "%sexact Nat.le_trans %s %s\n", ind, hstep, hmul)
	}

	if kStep == 0 {
		emitClearLine(&sb, "", g.allHypNames)
		ihVar := g.fresh("_ih")
		fmt.Fprintf(&sb, "induction %s with\n", ev)
		sb.WriteString("| zero =>\n")
		emitBaseProof(&sb, "  ", 0, "0")
		fmt.Fprintf(&sb, "| succ %s %s =>\n", jVar, ihVar)
		emitStepBlock("  ", ihVar, jVar, fmt.Sprintf("(%s + 1)", jVar))
		return strings.TrimRight(sb.String(), "\n"), true
	}

	if kStep == K {
		hk := g.fresh("_hk")
		kVar := g.fresh("_k")
		ihVar := g.fresh("_ih")
		fmt.Fprintf(&sb, "have %s : %d ≤ %s := by omega\n", hk, kStep, ev)
		fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk)
		emitClearLine(&sb, "", append([]string{hk}, g.allHypNames...))
		fmt.Fprintf(&sb, "induction %s with\n", kVar)
		sb.WriteString("| zero =>\n")
		emitBaseProof(&sb, "  ", kStep, fmt.Sprintf("(%d + 0)", kStep))
		fmt.Fprintf(&sb, "| succ %s %s =>\n", jVar, ihVar)
		emitStepBlock("  ", ihVar, fmt.Sprintf("(%d + %s)", kStep, jVar), fmt.Sprintf("(%d + (%s + 1))", kStep, jVar))
		return strings.TrimRight(sb.String(), "\n"), true
	}

	// kStep > K: peel K .. kStep-1 and run shifted induction from kStep.
	hlt := g.fresh("_hlt")
	hge := g.fresh("_hge")
	kVar := g.fresh("_k")
	ihVar := g.fresh("_ih")
	fmt.Fprintf(&sb, "rcases Nat.lt_or_ge %s %d with %s | %s\n", ev, kStep, hlt, hge)
	count := kStep - K
	if count == 1 {
		heq := g.fresh("_heq")
		fmt.Fprintf(&sb, "· have %s : %s = %d := by omega\n", heq, ev, K)
		fmt.Fprintf(&sb, "  subst %s\n", heq)
		emitBaseProof(&sb, "  ", K, strconv.FormatInt(K, 10))
	} else {
		hcases := g.fresh("_hcases")
		disj := make([]string, 0, count)
		rfls := make([]string, 0, count)
		for m := K; m < kStep; m++ {
			disj = append(disj, fmt.Sprintf("%s = %d", ev, m))
			rfls = append(rfls, "rfl")
		}
		fmt.Fprintf(&sb, "· have %s : %s := by omega\n", hcases, strings.Join(disj, " ∨ "))
		fmt.Fprintf(&sb, "  rcases %s with %s\n", hcases, strings.Join(rfls, " | "))
		for m := K; m < kStep; m++ {
			sb.WriteString("  · ")
			var bBuf strings.Builder
			emitBaseProof(&bBuf, "    ", m, strconv.FormatInt(m, 10))
			sb.WriteString(strings.TrimLeft(bBuf.String(), " "))
		}
	}
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hge)
	emitClearLine(&sb, "  ", append([]string{hge}, g.allHypNames...))
	fmt.Fprintf(&sb, "  induction %s with\n", kVar)
	sb.WriteString("  | zero =>\n")
	emitBaseProof(&sb, "    ", kStep, fmt.Sprintf("(%d + 0)", kStep))
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	emitStepBlock("    ", ihVar, fmt.Sprintf("(%d + %s)", kStep, jVar), fmt.Sprintf("(%d + (%s + 1))", kStep, jVar))
	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 3: Power Monotonicity, Base/Exponent Comparison & Parametric Lifting
// ============================================================================

type linNatExpr struct {
	c      int64
	coeffs map[string]int64
}

func toLinNatExpr(node arithNode) (linNatExpr, bool) {
	switch n := node.(type) {
	case intLit:
		if !n.val.IsInt64() || n.val.Sign() < 0 {
			return linNatExpr{}, false
		}
		return linNatExpr{c: n.val.Int64(), coeffs: map[string]int64{}}, true
	case varRef:
		return linNatExpr{c: 0, coeffs: map[string]int64{n.name: 1}}, true
	case binArith:
		switch n.op {
		case tokPlus:
			l, okL := toLinNatExpr(n.left)
			r, okR := toLinNatExpr(n.right)
			if !okL || !okR {
				return linNatExpr{}, false
			}
			out := linNatExpr{c: l.c + r.c, coeffs: make(map[string]int64, len(l.coeffs)+len(r.coeffs))}
			for k, v := range l.coeffs {
				out.coeffs[k] += v
			}
			for k, v := range r.coeffs {
				out.coeffs[k] += v
			}
			return out, true
		case tokStar:
			if il, ok := n.left.(intLit); ok && il.val.IsInt64() && il.val.Sign() >= 0 {
				r, okR := toLinNatExpr(n.right)
				if !okR {
					return linNatExpr{}, false
				}
				k := il.val.Int64()
				out := linNatExpr{c: r.c * k, coeffs: make(map[string]int64, len(r.coeffs))}
				for nm, v := range r.coeffs {
					if v*k != 0 {
						out.coeffs[nm] = v * k
					}
				}
				return out, true
			}
			if il, ok := n.right.(intLit); ok && il.val.IsInt64() && il.val.Sign() >= 0 {
				l, okL := toLinNatExpr(n.left)
				if !okL {
					return linNatExpr{}, false
				}
				k := il.val.Int64()
				out := linNatExpr{c: l.c * k, coeffs: make(map[string]int64, len(l.coeffs))}
				for nm, v := range l.coeffs {
					if v*k != 0 {
						out.coeffs[nm] = v * k
					}
				}
				return out, true
			}
			return linNatExpr{}, false
		default:
			return linNatExpr{}, false
		}
	default:
		return linNatExpr{}, false
	}
}

// proveRelSound checks whether `a ≤ b` (or `a < b` when strict=true) is
// mathematically guaranteed over Nat from `g.hyps` and provable by `omega`.
func proveRelSound(a, b arithNode, strict bool, g *inductGoal) bool {
	need := int64(0)
	if strict {
		need = 1
	}

	// 1. Constant vs constant.
	if al, okA := a.(intLit); okA {
		if bl, okB := b.(intLit); okB {
			if strict {
				return al.val.Cmp(bl.val) < 0
			}
			return al.val.Cmp(bl.val) <= 0
		}
	}

	// 2. Linear domination using verified variable lower bounds (all linear -> omega proves it).
	la, okLA := toLinNatExpr(a)
	lb, okLB := toLinNatExpr(b)
	if okLA && okLB {
		dom := true
		minDiff := lb.c - la.c
		allVars := make(map[string]bool)
		for v := range la.coeffs {
			allVars[v] = true
		}
		for v := range lb.coeffs {
			allVars[v] = true
		}
		for v := range allVars {
			dc := lb.coeffs[v] - la.coeffs[v]
			if dc < 0 {
				dom = false
				break
			}
			minDiff += dc * g.varLB[v]
		}
		if dom && minDiff >= need {
			return true
		}
	}

	// 3. Direct transitive closure over hypothesis inequality graph (handles non-linear identical atoms too).
	type edge struct {
		to     string
		strict bool
	}
	adj := make(map[string][]edge)
	addEdge := func(u, v string, st bool) {
		adj[u] = append(adj[u], edge{to: v, strict: st})
	}
	for _, h := range g.hyps {
		lk := arithCanonKey(h.prop.left)
		rk := arithCanonKey(h.prop.right)
		switch h.prop.op {
		case tokLe:
			addEdge(lk, rk, false)
		case tokLt:
			addEdge(lk, rk, true)
		case tokGe:
			addEdge(rk, lk, false)
		case tokGt:
			addEdge(rk, lk, true)
		case tokEq:
			addEdge(lk, rk, false)
			addEdge(rk, lk, false)
		}
	}

	src := arithCanonKey(a)
	dst := arithCanonKey(b)
	if !strict && src == dst {
		return true
	}

	type state struct {
		node   string
		gotStr bool
	}
	visited := map[state]bool{{node: src, gotStr: false}: true}
	queue := []state{{node: src, gotStr: false}}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, e := range adj[cur.node] {
			ns := state{node: e.to, gotStr: cur.gotStr || e.strict}
			if ns.node == dst && (!strict || ns.gotStr) {
				return true
			}
			if !visited[ns] {
				visited[ns] = true
				queue = append(queue, ns)
			}
		}
	}
	return false
}

func synthPowerMonotonicity(g *inductGoal) (string, bool) {
	// 3A. Lower bound `1 ≤ A ^ E` or `0 < A ^ E` (when `1 ≤ A` is guaranteed).
	if hiPow, okH := g.hi.(binArith); okH && hiPow.op == tokCaret {
		isOneBound := false
		if loLit, okL := g.lo.(intLit); okL {
			if (!g.strict && loLit.val.Cmp(big.NewInt(1)) == 0) || (g.strict && loLit.val.Sign() == 0) {
				isOneBound = true
			}
		}
		if isOneBound && proveRelSound(intLit{big.NewInt(1)}, hiPow.left, false, g) {
			return emitOneLePowProof(g, hiPow.left, hiPow.right), true
		}
	}

	// 3B & 3C. Power vs Power: `A ^ E1 ≤/< B ^ E2`.
	if loPow, okL := g.lo.(binArith); okL && loPow.op == tokCaret {
		if hiPow, okH := g.hi.(binArith); okH && hiPow.op == tokCaret {
			// 3B: Same exponent (`A ^ E ≤/< B ^ E`).
			if arithCanonKey(loPow.right) == arithCanonKey(hiPow.right) {
				if !g.strict && proveRelSound(loPow.left, hiPow.left, false, g) {
					return emitBaseMonoLeProof(g, loPow.left, hiPow.left, loPow.right), true
				}
				if g.strict && proveRelSound(loPow.left, hiPow.left, true, g) &&
					proveRelSound(intLit{big.NewInt(1)}, loPow.right, false, g) {
					return emitBaseMonoLtProof(g, loPow.left, hiPow.left, loPow.right), true
				}
			}

			// 3C: Same base (`A ^ E1 ≤/< A ^ E2`).
			if arithCanonKey(loPow.left) == arithCanonKey(hiPow.left) {
				if !g.strict && proveRelSound(intLit{big.NewInt(1)}, loPow.left, false, g) &&
					proveRelSound(loPow.right, hiPow.right, false, g) {
					return emitExpMonoLeProof(g, loPow.left, loPow.right, hiPow.right), true
				}
				if g.strict && proveRelSound(intLit{big.NewInt(2)}, loPow.left, false, g) &&
					proveRelSound(loPow.right, hiPow.right, true, g) {
					return emitExpMonoLtProof(g, loPow.left, loPow.right, hiPow.right), true
				}
			}
		}
	}

	// 3D. Constant-base exponential comparison (`c1 * b1^(a1*n+d1) ≤/< c2 * b2^(a2*n+d2)`).
	if len(g.vars) == 1 {
		if proof, ok := synthConstExpVsConstExp(g); ok {
			return proof, true
		}
	}

	// 3E. Parametric base lifting (`b ≤ a → (K ≤ n →) P(n) </≤ a ^ (scale*n + offset)` with b >= 2).
	if len(g.vars) == 2 {
		if proof, ok := synthParametricBaseLift(g); ok {
			return proof, true
		}
	}

	return "", false
}

func emitOneLePowProof(g *inductGoal, base, exp arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(base, nil, "", nil)
	eStr := renderInductArith(exp, nil, "", nil)
	hbase := g.fresh("_hbase")
	hpow := g.fresh("_hpow")
	eVar := g.fresh("_e")
	kVar := g.fresh("_k")
	ihVar := g.fresh("_ih")
	hmul := g.fresh("_hmul")
	hres := g.fresh("_hres")

	fmt.Fprintf(&sb, "have %s : 1 ≤ %s := by omega\n", hbase, aStr)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, 1 ≤ %s ^ %s := by\n", hpow, eVar, aStr, eVar)
	fmt.Fprintf(&sb, "  intro %s\n", eVar)
	fmt.Fprintf(&sb, "  induction %s with\n", eVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", kVar, ihVar)
	sb.WriteString("    rw [Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    have %s : 1 * 1 ≤ %s ^ %s * %s := Nat.mul_le_mul %s %s\n", hmul, aStr, kVar, aStr, ihVar, hbase)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "have %s := %s (%s)\n", hres, hpow, eStr)
	sb.WriteString("omega")
	return sb.String()
}

func emitBaseMonoLeProof(g *inductGoal, aNode, bNode, expNode arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(aNode, nil, "", nil)
	bStr := renderInductArith(bNode, nil, "", nil)
	eStr := renderInductArith(expNode, nil, "", nil)
	hab := g.fresh("_hab")
	hpow := g.fresh("_hpow")
	eVar := g.fresh("_e")
	kVar := g.fresh("_k")
	ihVar := g.fresh("_ih")

	fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hab, aStr, bStr)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ^ %s ≤ %s ^ %s := by\n", hpow, eVar, aStr, eVar, bStr, eVar)
	fmt.Fprintf(&sb, "  intro %s\n", eVar)
	fmt.Fprintf(&sb, "  induction %s with\n", eVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", kVar, ihVar)
	sb.WriteString("    rw [Nat.pow_succ, Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    exact Nat.mul_le_mul %s %s\n", ihVar, hab)
	fmt.Fprintf(&sb, "exact %s (%s)", hpow, eStr)
	return sb.String()
}

func emitBaseMonoLtProof(g *inductGoal, aNode, bNode, expNode arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(aNode, nil, "", nil)
	bStr := renderInductArith(bNode, nil, "", nil)
	eStr := renderInductArith(expNode, nil, "", nil)
	hab := g.fresh("_hab")
	he := g.fresh("_he")
	hpow := g.fresh("_hpow")
	kVar := g.fresh("_k")
	jVar := g.fresh("_j")
	ihVar := g.fresh("_ih")
	hbpos := g.fresh("_hbpos")
	h1 := g.fresh("_h1")
	h2 := g.fresh("_h2")
	hk := g.fresh("_hk")
	hres := g.fresh("_hres")
	heq := g.fresh("_heq")

	fmt.Fprintf(&sb, "have %s : %s < %s := by omega\n", hab, aStr, bStr)
	fmt.Fprintf(&sb, "have %s : 1 ≤ %s := by omega\n", he, eStr)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ^ (%s + 1) < %s ^ (%s + 1) := by\n", hpow, kVar, aStr, kVar, bStr, kVar)
	fmt.Fprintf(&sb, "  intro %s\n", kVar)
	fmt.Fprintf(&sb, "  induction %s with\n", kVar)
	sb.WriteString("  | zero =>\n")
	sb.WriteString("    simp only [Nat.zero_add, Nat.pow_one]\n")
	fmt.Fprintf(&sb, "    exact %s\n", hab)
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	fmt.Fprintf(&sb, "    have %s : 0 < %s ^ (%s + 1) := by omega\n", hbpos, bStr, jVar)
	fmt.Fprintf(&sb, "    have %s : %s ^ (%s + 1) * %s ≤ %s ^ (%s + 1) * %s := Nat.mul_le_mul_right (%s) (Nat.le_of_lt %s)\n",
		h1, aStr, jVar, aStr, bStr, jVar, aStr, aStr, ihVar)
	fmt.Fprintf(&sb, "    have %s : %s ^ (%s + 1) * %s < %s ^ (%s + 1) * %s := Nat.mul_lt_mul_of_pos_left %s %s\n",
		h2, bStr, jVar, aStr, bStr, jVar, bStr, hab, hbpos)
	sb.WriteString("    rw [Nat.pow_succ, Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    exact Nat.lt_of_le_of_lt %s %s\n", h1, h2)
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk, he)
	fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hpow, kVar)
	fmt.Fprintf(&sb, "have %s : %s + 1 = %s := by omega\n", heq, kVar, eStr)
	fmt.Fprintf(&sb, "rw [%s] at %s\n", heq, hres)
	fmt.Fprintf(&sb, "exact %s", hres)
	return sb.String()
}

func emitExpMonoLeProof(g *inductGoal, aNode, e1Node, e2Node arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(aNode, nil, "", nil)
	e1Str := renderInductArith(e1Node, nil, "", nil)
	e2Str := renderInductArith(e2Node, nil, "", nil)
	ha := g.fresh("_ha")
	he := g.fresh("_he")
	hstep := g.fresh("_hstep")
	kVar := g.fresh("_k")
	jVar := g.fresh("_j")
	ihVar := g.fresh("_ih")
	hm := g.fresh("_hm")
	hk := g.fresh("_hk")
	hres := g.fresh("_hres")

	fmt.Fprintf(&sb, "have %s : 1 ≤ %s := by omega\n", ha, aStr)
	fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", he, e1Str, e2Str)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ^ (%s) ≤ %s ^ ((%s) + %s) := by\n", hstep, kVar, aStr, e1Str, aStr, e1Str, kVar)
	fmt.Fprintf(&sb, "  intro %s\n", kVar)
	fmt.Fprintf(&sb, "  induction %s with\n", kVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	sb.WriteString("    rw [← Nat.add_assoc, Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    have %s : %s ^ ((%s) + %s) * 1 ≤ %s ^ ((%s) + %s) * %s := Nat.mul_le_mul_left _ %s\n",
		hm, aStr, e1Str, jVar, aStr, e1Str, jVar, aStr, ha)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk, he)
	fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hstep, kVar)
	fmt.Fprintf(&sb, "rw [← %s] at %s\n", hk, hres)
	fmt.Fprintf(&sb, "exact %s", hres)
	return sb.String()
}

func emitExpMonoLtProof(g *inductGoal, aNode, e1Node, e2Node arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(aNode, nil, "", nil)
	e1Str := renderInductArith(e1Node, nil, "", nil)
	e2Str := renderInductArith(e2Node, nil, "", nil)
	ha := g.fresh("_ha")
	he := g.fresh("_he")
	hpos1 := g.fresh("_hpos1")
	eVar := g.fresh("_e")
	hstep := g.fresh("_hstep")
	kVar := g.fresh("_k")
	jVar := g.fresh("_j")
	ihVar := g.fresh("_ih")
	hp := g.fresh("_hp")
	hm := g.fresh("_hm")
	hk := g.fresh("_hk")
	hres := g.fresh("_hres")
	heq := g.fresh("_heq")

	fmt.Fprintf(&sb, "have %s : 2 ≤ %s := by omega\n", ha, aStr)
	fmt.Fprintf(&sb, "have %s : (%s) + 1 ≤ %s := by omega\n", he, e1Str, e2Str)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, 1 ≤ %s ^ %s := by\n", hpos1, eVar, aStr, eVar)
	fmt.Fprintf(&sb, "  intro %s\n", eVar)
	fmt.Fprintf(&sb, "  induction %s with\n", eVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	sb.WriteString("    rw [Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    have %s : 1 * 1 ≤ %s ^ %s * %s := Nat.mul_le_mul %s (by omega)\n", hm, aStr, jVar, aStr, ihVar)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s ^ (%s) < %s ^ ((%s) + (%s + 1)) := by\n", hstep, kVar, aStr, e1Str, aStr, e1Str, kVar)
	fmt.Fprintf(&sb, "  intro %s\n", kVar)
	fmt.Fprintf(&sb, "  induction %s with\n", kVar)
	sb.WriteString("  | zero =>\n")
	sb.WriteString("    rw [Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    have %s : 1 ≤ %s ^ (%s) := %s (%s)\n", hp, aStr, e1Str, hpos1, e1Str)
	fmt.Fprintf(&sb, "    have %s : %s ^ (%s) * 2 ≤ %s ^ (%s) * %s := Nat.mul_le_mul_left _ %s\n", hm, aStr, e1Str, aStr, e1Str, aStr, ha)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	sb.WriteString("    rw [← Nat.add_assoc, Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    have %s : %s ^ ((%s) + (%s + 1)) * 1 ≤ %s ^ ((%s) + (%s + 1)) * %s := Nat.mul_le_mul_left _ (by omega)\n",
		hm, aStr, e1Str, jVar, aStr, e1Str, jVar, aStr)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk, he)
	fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hstep, kVar)
	fmt.Fprintf(&sb, "have %s : (%s) + (%s + 1) = %s := by omega\n", heq, e1Str, kVar, e2Str)
	fmt.Fprintf(&sb, "rw [%s] at %s\n", heq, hres)
	fmt.Fprintf(&sb, "exact %s", hres)
	return sb.String()
}

func synthConstExpVsConstExp(g *inductGoal) (string, bool) {
	v := g.vars[0]
	K := g.varLB[v]
	loExp, okL := matchConstBaseExp(g.lo, v)
	hiExp, okH := matchConstBaseExp(g.hi, v)
	if !okL || !okH {
		return "", false
	}
	if loExp.stepMul.Cmp(hiExp.stepMul) > 0 {
		return "", false
	}
	if loExp.scale*K+loExp.offset > 64 || hiExp.scale*K+hiExp.offset > 64 {
		return "", false
	}

	env := map[string]*big.Int{v: big.NewInt(K)}
	lv, ok1 := evalNatArithExact(g.lo, env)
	rv, ok2 := evalNatArithExact(g.hi, env)
	if !ok1 || !ok2 {
		return "", false
	}
	if g.strict {
		if lv.Cmp(rv) >= 0 {
			return "", false
		}
	} else {
		if lv.Cmp(rv) > 0 {
			return "", false
		}
	}

	var sb strings.Builder
	g.emitIntro(&sb)

	jVar := g.fresh("_j")
	ihVar := g.fresh("_ih")
	var nCur, nNext string
	if K == 0 {
		emitClearLine(&sb, "", g.allHypNames)
		fmt.Fprintf(&sb, "induction %s with\n", v)
		nCur = jVar
		nNext = fmt.Sprintf("(%s + 1)", jVar)
	} else {
		hk := g.fresh("_hk")
		kVar := g.fresh("_k")
		fmt.Fprintf(&sb, "have %s : %d ≤ %s := by omega\n", hk, K, v)
		fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk)
		emitClearLine(&sb, "", append([]string{hk}, g.allHypNames...))
		fmt.Fprintf(&sb, "induction %s with\n", kVar)
		nCur = fmt.Sprintf("(%d + %s)", K, jVar)
		nNext = fmt.Sprintf("(%d + (%s + 1))", K, jVar)
	}
	sb.WriteString("| zero => decide\n")
	fmt.Fprintf(&sb, "| succ %s %s =>\n", jVar, ihVar)
	hpowL := g.fresh("_hpowL")
	hpowR := g.fresh("_hpowR")
	emitConstExpStep(&sb, "  ", loExp, g.lo, v, nCur, nNext, hpowL, g.fresh)
	emitConstExpStep(&sb, "  ", hiExp, g.hi, v, nCur, nNext, hpowR, g.fresh)
	sb.WriteString("  omega")
	return sb.String(), true
}

func synthParametricBaseLift(g *inductGoal) (string, bool) {
	hiPow, okH := g.hi.(binArith)
	if !okH || hiPow.op != tokCaret {
		return "", false
	}
	baseVar, okB := hiPow.left.(varRef)
	if !okB {
		return "", false
	}
	bMin := g.varLB[baseVar.name]
	if bMin < 2 {
		return "", false
	}
	var expVar string
	for _, v := range g.vars {
		if v != baseVar.name {
			expVar = v
		}
	}
	if nodeMentionsVar(g.lo, baseVar.name) || nodeMentionsVar(hiPow.right, baseVar.name) {
		return "", false
	}
	// Replace baseVar with constant bMin in hi and plan Engine 1.
	constHi := binArith{op: tokCaret, left: intLit{big.NewInt(bMin)}, right: hiPow.right}
	K := g.varLB[expVar]
	plan, ok := planPolyVsConstExp(g.lo, constHi, expVar, K, g.strict)
	if !ok {
		return "", false
	}

	var sb strings.Builder
	g.emitIntro(&sb)
	loStr := renderInductArith(g.lo, nil, "", nil)
	constHiStr := renderInductArith(constHi, nil, "", nil)
	expStr := renderInductArith(hiPow.right, nil, "", nil)
	relOp := "≤"
	if g.strict {
		relOp = "<"
	}

	// Prove `hconst : ∀ expVar : Nat, (K ≤ expVar →) P(expVar) </≤ bMin ^ E(expVar)`
	hconst := g.fresh("_hconst")
	if K == 0 {
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %s %s %s := by\n", hconst, expVar, loStr, relOp, constHiStr)
		fmt.Fprintf(&sb, "  intro %s\n", expVar)
		emitPolyVsConstExpBody(&sb, "  ", g.lo, constHi, g.strict, plan, nil, g.fresh)
	} else {
		hK := g.fresh("_hK")
		fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %d ≤ %s → %s %s %s := by\n", hconst, expVar, K, expVar, loStr, relOp, constHiStr)
		fmt.Fprintf(&sb, "  intro %s %s\n", expVar, hK)
		emitPolyVsConstExpBody(&sb, "  ", g.lo, constHi, g.strict, plan, []string{hK}, g.fresh)
	}

	// Prove `hmono : ∀ _e : Nat, bMin ^ _e ≤ baseVar ^ _e`
	hb := g.fresh("_hb")
	hmono := g.fresh("_hmono")
	eVar := g.fresh("_e")
	kVar := g.fresh("_k")
	ihVar := g.fresh("_ih")
	fmt.Fprintf(&sb, "have %s : %d ≤ %s := by omega\n", hb, bMin, baseVar.name)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, %d ^ %s ≤ %s ^ %s := by\n", hmono, eVar, bMin, eVar, baseVar.name, eVar)
	fmt.Fprintf(&sb, "  intro %s\n", eVar)
	fmt.Fprintf(&sb, "  induction %s with\n", eVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", kVar, ihVar)
	sb.WriteString("    rw [Nat.pow_succ, Nat.pow_succ]\n")
	fmt.Fprintf(&sb, "    exact Nat.mul_le_mul %s %s\n", ihVar, hb)

	h1 := g.fresh("_h1")
	h2 := g.fresh("_h2")
	if K == 0 {
		fmt.Fprintf(&sb, "have %s := %s %s\n", h1, hconst, expVar)
	} else {
		fmt.Fprintf(&sb, "have %s := %s %s (by omega)\n", h1, hconst, expVar)
	}
	fmt.Fprintf(&sb, "have %s := %s (%s)\n", h2, hmono, expStr)
	sb.WriteString("omega")
	return sb.String(), true
}

// ============================================================================
// Engine 4: Factorial (`noetherFact`) Threshold & Monotonicity Inequalities
// ============================================================================

func emitFactStep(sb *strings.Builder, indent string, ft factTerm, fullNode arithNode, v, nCur, nNext, hfactName string, fresh func(string) string) (factorExpr string) {
	argCur := renderInductArith(ft.argNode, map[string]string{v: nCur}, "", nil)
	argNext := renderInductArith(ft.argNode, map[string]string{v: nNext}, "", nil)
	hiCur := renderInductArith(fullNode, map[string]string{v: nCur}, "", nil)
	hiNext := renderInductArith(fullNode, map[string]string{v: nNext}, "", nil)

	factorExpr = fmt.Sprintf("(%s + 1)", argCur)
	harg := fresh("_harg")
	fmt.Fprintf(sb, "%shave %s : %s = %s + 1 := by omega\n", indent, harg, argNext, argCur)

	if ft.coeff.Cmp(big.NewInt(1)) == 0 {
		fmt.Fprintf(sb, "%shave %s : %s = %s * %s := by\n", indent, hfactName, hiNext, factorExpr, hiCur)
		fmt.Fprintf(sb, "%s  rw [%s]\n", indent, harg)
		fmt.Fprintf(sb, "%s  rfl\n", indent)
		return factorExpr
	}

	hf0 := fresh("_hf0")
	fmt.Fprintf(sb, "%shave %s : noetherFact (%s) = %s * noetherFact (%s) := by\n", indent, hf0, argNext, factorExpr, argCur)
	fmt.Fprintf(sb, "%s  rw [%s]\n", indent, harg)
	fmt.Fprintf(sb, "%s  rfl\n", indent)
	fmt.Fprintf(sb, "%shave %s : %s = %s * %s := by\n", indent, hfactName, hiNext, factorExpr, hiCur)
	fmt.Fprintf(sb, "%s  rw [%s]\n", indent, hf0)
	fmt.Fprintf(sb, "%s  grind\n", indent)
	return factorExpr
}

func synthFactInequality(g *inductGoal) (string, bool) {
	// 4C: Factorial monotonicity `noetherFact A ≤ noetherFact B` when `A ≤ B`.
	if !g.strict {
		if loC, okL := g.lo.(callArith); okL && loC.fn == "noetherFact" && len(loC.args) == 1 {
			if hiC, okH := g.hi.(callArith); okH && hiC.fn == "noetherFact" && len(hiC.args) == 1 {
				if proveRelSound(loC.args[0], hiC.args[0], false, g) {
					return emitFactMonoProof(g, loC.args[0], hiC.args[0]), true
				}
			}
		}
	}

	if len(g.vars) != 1 {
		return "", false
	}
	v := g.vars[0]
	ft, okF := matchFactTerm(g.hi, v)
	if !okF {
		return "", false
	}

	// 4A: Constant-base exponential vs factorial (`L_coef * b^(a*n + c) </≤ R_coef * noetherFact (n + d)`).
	if exp, okE := matchConstBaseExp(g.lo, v); okE {
		return synthExpVsFact(g, v, exp, ft)
	}

	// 4B: Univariate polynomial vs factorial (`P(n) </≤ R_coef * noetherFact (n + d)`).
	return synthPolyVsFact(g, v, ft)
}

func emitFactMonoProof(g *inductGoal, aNode, bNode arithNode) string {
	var sb strings.Builder
	g.emitIntro(&sb)
	aStr := renderInductArith(aNode, nil, "", nil)
	bStr := renderInductArith(bNode, nil, "", nil)
	hab := g.fresh("_hab")
	hstep := g.fresh("_hstep")
	kVar := g.fresh("_k")
	jVar := g.fresh("_j")
	ihVar := g.fresh("_ih")
	harg := g.fresh("_harg")
	hf := g.fresh("_hf")
	hm := g.fresh("_hm")
	hk := g.fresh("_hk")
	hres := g.fresh("_hres")

	fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hab, aStr, bStr)
	fmt.Fprintf(&sb, "have %s : ∀ %s : Nat, noetherFact (%s) ≤ noetherFact ((%s) + %s) := by\n", hstep, kVar, aStr, aStr, kVar)
	fmt.Fprintf(&sb, "  intro %s\n", kVar)
	fmt.Fprintf(&sb, "  induction %s with\n", kVar)
	sb.WriteString("  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s %s =>\n", jVar, ihVar)
	fmt.Fprintf(&sb, "    have %s : (%s) + (%s + 1) = ((%s) + %s) + 1 := by omega\n", harg, aStr, jVar, aStr, jVar)
	fmt.Fprintf(&sb, "    have %s : noetherFact ((%s) + (%s + 1)) = (((%s) + %s) + 1) * noetherFact ((%s) + %s) := by\n",
		hf, aStr, jVar, aStr, jVar, aStr, jVar)
	fmt.Fprintf(&sb, "      rw [%s]\n", harg)
	sb.WriteString("      rfl\n")
	fmt.Fprintf(&sb, "    have %s : 1 * noetherFact ((%s) + %s) ≤ (((%s) + %s) + 1) * noetherFact ((%s) + %s) := Nat.mul_le_mul_right _ (by omega)\n",
		hm, aStr, jVar, aStr, jVar, aStr, jVar)
	fmt.Fprintf(&sb, "    rw [%s]\n", hf)
	sb.WriteString("    omega\n")
	fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk, hab)
	fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hstep, kVar)
	fmt.Fprintf(&sb, "rw [← %s] at %s\n", hk, hres)
	fmt.Fprintf(&sb, "exact %s", hres)
	return sb.String()
}

func synthExpVsFact(g *inductGoal, v string, exp constBaseExp, ft factTerm) (string, bool) {
	if !exp.stepMul.IsInt64() {
		return "", false
	}
	B := exp.stepMul.Int64()
	if B > 30 {
		return "", false
	}
	K := g.varLB[v]
	needStep := B - ft.offset - 1
	if needStep < 0 {
		needStep = 0
	}
	kStep := K
	if needStep > kStep {
		kStep = needStep
	}
	if kStep > 25 || kStep-K > 20 || kStep+ft.offset > 25 {
		return "", false
	}

	// Exact soundness verification for all m ∈ [K, kStep].
	env := map[string]*big.Int{v: new(big.Int)}
	for m := K; m <= kStep; m++ {
		env[v].SetInt64(m)
		lv, okL := evalNatArithExact(g.lo, env)
		rv, okR := evalNatArithExact(g.hi, env)
		if !okL || !okR {
			return "", false
		}
		cmp := lv.Cmp(rv)
		if g.strict {
			if cmp >= 0 {
				return "", false
			}
		} else {
			if cmp > 0 {
				return "", false
			}
		}
	}

	var sb strings.Builder
	g.emitIntro(&sb)

	emitInduct := func(ind, indVar string, shifted bool) {
		jVar := g.fresh("_j")
		ihVar := g.fresh("_ih")
		var nCur, nNext string
		if shifted {
			nCur = fmt.Sprintf("(%d + %s)", kStep, jVar)
			nNext = fmt.Sprintf("(%d + (%s + 1))", kStep, jVar)
		} else {
			nCur = jVar
			nNext = fmt.Sprintf("(%s + 1)", jVar)
		}
		fmt.Fprintf(&sb, "%sinduction %s with\n", ind, indVar)
		fmt.Fprintf(&sb, "%s| zero => decide\n", ind)
		fmt.Fprintf(&sb, "%s| succ %s %s =>\n", ind, jVar, ihVar)
		stepInd := ind + "  "
		hpow := g.fresh("_hpow")
		hfact := g.fresh("_hfact")
		emitConstExpStep(&sb, stepInd, exp, g.lo, v, nCur, nNext, hpow, g.fresh)
		factor := emitFactStep(&sb, stepInd, ft, g.hi, v, nCur, nNext, hfact, g.fresh)
		loCur := renderInductArith(g.lo, map[string]string{v: nCur}, "", nil)
		hiCur := renderInductArith(g.hi, map[string]string{v: nCur}, "", nil)

		if g.strict {
			h1 := g.fresh("_h1")
			h2 := g.fresh("_h2")
			fmt.Fprintf(&sb, "%shave %s : %d * %s ≤ %s * %s := Nat.mul_le_mul_right _ (by omega)\n",
				stepInd, h1, B, loCur, factor, loCur)
			fmt.Fprintf(&sb, "%shave %s : %s * %s < %s * %s := Nat.mul_lt_mul_of_pos_left %s (by omega)\n",
				stepInd, h2, factor, loCur, factor, hiCur, ihVar)
			fmt.Fprintf(&sb, "%srw [%s, %s]\n", stepInd, hpow, hfact)
			fmt.Fprintf(&sb, "%sexact Nat.lt_of_le_of_lt %s %s\n", stepInd, h1, h2)
		} else {
			h1 := g.fresh("_h1")
			fmt.Fprintf(&sb, "%shave %s : %d * %s ≤ %s * %s := Nat.mul_le_mul (by omega) %s\n",
				stepInd, h1, B, loCur, factor, hiCur, ihVar)
			fmt.Fprintf(&sb, "%srw [%s, %s]\n", stepInd, hpow, hfact)
			fmt.Fprintf(&sb, "%sexact %s\n", stepInd, h1)
		}
	}

	if kStep == 0 {
		emitClearLine(&sb, "", g.allHypNames)
		emitInduct("", v, false)
		return strings.TrimRight(sb.String(), "\n"), true
	}
	if kStep == K {
		hk := g.fresh("_hk")
		kVar := g.fresh("_k")
		fmt.Fprintf(&sb, "have %s : %d ≤ %s := by omega\n", hk, kStep, v)
		fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk)
		emitClearLine(&sb, "", append([]string{hk}, g.allHypNames...))
		emitInduct("", kVar, true)
		return strings.TrimRight(sb.String(), "\n"), true
	}

	hlt := g.fresh("_hlt")
	hge := g.fresh("_hge")
	kVar := g.fresh("_k")
	fmt.Fprintf(&sb, "rcases Nat.lt_or_ge %s %d with %s | %s\n", v, kStep, hlt, hge)
	sb.WriteString("· ")
	var peelBuf strings.Builder
	emitPeelDecide(&peelBuf, "  ", v, K, kStep, g.fresh)
	sb.WriteString(strings.TrimLeft(peelBuf.String(), " "))
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hge)
	emitClearLine(&sb, "  ", append([]string{hge}, g.allHypNames...))
	emitInduct("  ", kVar, true)
	return strings.TrimRight(sb.String(), "\n"), true
}

func synthPolyVsFact(g *inductGoal, v string, ft factTerm) (string, bool) {
	pLo, subConsts, okP := natPolyWithFallSubs(g.lo, []string{v}, v, 6)
	if !okP {
		return "", false
	}

	K := g.varLB[v]
	vPoly := newRatPoly([]string{v})
	vPoly.setExp([]int{1}, big.NewRat(1, 1))
	onePoly := newRatPolyConst([]string{v}, big.NewRat(1, 1))
	pNext := substituteRatPoly(pLo, []string{v}, []*ratPoly{vPoly.add(onePoly)})
	// Factor at step n -> n+1 is (n + offset + 1).
	facPoly := vPoly.add(newRatPolyConst([]string{v}, big.NewRat(ft.offset+1, 1)))

	var stepPoly *ratPoly
	if g.strict {
		stepPoly = facPoly.mul(pLo.add(onePoly)).sub(pNext.add(onePoly))
	} else {
		stepPoly = facPoly.mul(pLo).sub(pNext)
	}

	minStart := K
	if len(subConsts) > 0 && subConsts[len(subConsts)-1] > minStart {
		minStart = subConsts[len(subConsts)-1]
	}

	kStep := int64(-1)
	var diffShift *ratPoly
	jVar := g.fresh("_j")
	jPoly := newRatPoly([]string{jVar})
	jPoly.setExp([]int{1}, big.NewRat(1, 1))

	for m := minStart; m <= minStart+20 && m <= 20; m++ {
		if m+ft.offset > 20 {
			break
		}
		shift := jPoly.add(newRatPolyConst([]string{jVar}, big.NewRat(m, 1)))
		cand := substituteRatPoly(stepPoly, []string{jVar}, []*ratPoly{shift})
		if isIntPolyAllNonneg(cand) {
			kStep = m
			diffShift = cand
			break
		}
	}
	if kStep < 0 {
		return "", false
	}

	// Exact soundness verification across m ∈ [K, kStep].
	env := map[string]*big.Int{v: new(big.Int)}
	for m := K; m <= kStep; m++ {
		env[v].SetInt64(m)
		lv, okL := evalNatArithExact(g.lo, env)
		rv, okR := evalNatArithExact(g.hi, env)
		if !okL || !okR {
			return "", false
		}
		cmp := lv.Cmp(rv)
		if g.strict {
			if cmp >= 0 {
				return "", false
			}
		} else {
			if cmp > 0 {
				return "", false
			}
		}
	}

	var sb strings.Builder
	g.emitIntro(&sb)

	emitInduct := func(ind, indVar string, shifted bool) {
		ihVar := g.fresh("_ih")
		var nCur, nNext string
		if shifted {
			nCur = fmt.Sprintf("(%d + %s)", kStep, jVar)
			nNext = fmt.Sprintf("(%d + (%s + 1))", kStep, jVar)
		} else {
			nCur = jVar
			nNext = fmt.Sprintf("(%s + 1)", jVar)
		}
		fmt.Fprintf(&sb, "%sinduction %s with\n", ind, indVar)
		fmt.Fprintf(&sb, "%s| zero => decide\n", ind)
		fmt.Fprintf(&sb, "%s| succ %s %s =>\n", ind, jVar, ihVar)
		stepInd := ind + "  "

		hfact := g.fresh("_hfact")
		factor := emitFactStep(&sb, stepInd, ft, g.hi, v, nCur, nNext, hfact, g.fresh)
		loCur := renderInductArith(g.lo, map[string]string{v: nCur}, "", nil)
		loNext := renderInductArith(g.lo, map[string]string{v: nNext}, "", nil)
		hiCur := renderInductArith(g.hi, map[string]string{v: nCur}, "", nil)

		hmul := g.fresh("_hmul")
		if g.strict {
			hih := g.fresh("_hih")
			fmt.Fprintf(&sb, "%shave %s : %s + 1 ≤ %s := %s\n", stepInd, hih, loCur, hiCur, ihVar)
			fmt.Fprintf(&sb, "%shave %s : %s * (%s + 1) ≤ %s * %s := Nat.mul_le_mul_left %s %s\n",
				stepInd, hmul, factor, loCur, factor, hiCur, factor, hih)
		} else {
			fmt.Fprintf(&sb, "%shave %s : %s * %s ≤ %s * %s := Nat.mul_le_mul_left %s %s\n",
				stepInd, hmul, factor, loCur, factor, hiCur, factor, ihVar)
		}

		rwNames, curRepl, nextRepl := emitSubRewrites(&sb, stepInd, subConsts, kStep, jVar, g.fresh)
		loCurNS := renderInductArith(g.lo, map[string]string{v: nCur}, v, curRepl)
		loNextNS := renderInductArith(g.lo, map[string]string{v: nNext}, v, nextRepl)
		diffStr := formatNonnegNatPoly(diffShift)

		var stepLo, stepHi, stepLoNS, stepHiNS string
		if g.strict {
			stepLo = fmt.Sprintf("(%s + 1)", loNext)
			stepHi = fmt.Sprintf("(%s * (%s + 1))", factor, loCur)
			stepLoNS = fmt.Sprintf("(%s + 1)", loNextNS)
			stepHiNS = fmt.Sprintf("(%s * (%s + 1))", factor, loCurNS)
		} else {
			stepLo = loNext
			stepHi = fmt.Sprintf("(%s * %s)", factor, loCur)
			stepLoNS = loNextNS
			stepHiNS = fmt.Sprintf("(%s * %s)", factor, loCurNS)
		}

		hstep := g.fresh("_hstep")
		hid := g.fresh("_hid")
		hnat := g.fresh("_hnat")
		fmt.Fprintf(&sb, "%shave %s : %s ≤ %s := by\n", stepInd, hstep, stepLo, stepHi)
		if len(rwNames) > 0 {
			fmt.Fprintf(&sb, "%s  simp only [%s]\n", stepInd, strings.Join(rwNames, ", "))
		}
		fmt.Fprintf(&sb, "%s  have %s : ((%s : Nat) : Int) = (((%s + (%s)) : Nat) : Int) := by grind\n",
			stepInd, hid, stepHiNS, stepLoNS, diffStr)
		fmt.Fprintf(&sb, "%s  have %s := Int.ofNat.inj %s\n", stepInd, hnat, hid)
		fmt.Fprintf(&sb, "%s  omega\n", stepInd)
		fmt.Fprintf(&sb, "%srw [%s]\n", stepInd, hfact)
		fmt.Fprintf(&sb, "%sexact Nat.le_trans %s %s\n", stepInd, hstep, hmul)
	}

	if kStep == 0 {
		emitClearLine(&sb, "", g.allHypNames)
		emitInduct("", v, false)
		return strings.TrimRight(sb.String(), "\n"), true
	}
	if kStep == K {
		hk := g.fresh("_hk")
		kVar := g.fresh("_k")
		fmt.Fprintf(&sb, "have %s : %d ≤ %s := by omega\n", hk, kStep, v)
		fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hk)
		emitClearLine(&sb, "", append([]string{hk}, g.allHypNames...))
		emitInduct("", kVar, true)
		return strings.TrimRight(sb.String(), "\n"), true
	}

	hlt := g.fresh("_hlt")
	hge := g.fresh("_hge")
	kVar := g.fresh("_k")
	fmt.Fprintf(&sb, "rcases Nat.lt_or_ge %s %d with %s | %s\n", v, kStep, hlt, hge)
	sb.WriteString("· ")
	var peelBuf strings.Builder
	emitPeelDecide(&peelBuf, "  ", v, K, kStep, g.fresh)
	sb.WriteString(strings.TrimLeft(peelBuf.String(), " "))
	fmt.Fprintf(&sb, "· obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le %s\n", kVar, hge)
	emitClearLine(&sb, "  ", append([]string{hge}, g.allHypNames...))
	emitInduct("  ", kVar, true)
	return strings.TrimRight(sb.String(), "\n"), true
}

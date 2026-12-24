package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"noether/internal/kernel"
)

// sosSynthResult holds an autonomously synthesized exact rational SOS
// decomposition p(x) - lowerBound = sum_i c_i * q_i(x)^2 with c_i >= 0.
type sosSynthResult struct {
	found      bool
	refuted    bool
	lowerBound *big.Rat
	terms      []kernel.SOSTerm
	witness    map[string]string
	vars       []string
	reason     string
}

// ============================================================================
// Exact Multivariate Polynomial over *big.Rat (stdlib only)
// ============================================================================

type ratPoly struct {
	vars  []string
	terms map[string]*big.Rat // canonical key "e0,e1,..." -> nonzero coeff
}

func newRatPoly(vars []string) *ratPoly {
	return &ratPoly{
		vars:  vars,
		terms: make(map[string]*big.Rat),
	}
}

func newRatPolyConst(vars []string, c *big.Rat) *ratPoly {
	p := newRatPoly(vars)
	if c != nil && c.Sign() != 0 {
		p.setExp(make([]int, len(vars)), new(big.Rat).Set(c))
	}
	return p
}

func monoKey(exps []int) string {
	if len(exps) == 0 {
		return ""
	}
	var sb strings.Builder
	for i, e := range exps {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(strconv.Itoa(e))
	}
	return sb.String()
}

func parseMonoKey(key string, nvars int) []int {
	out := make([]int, nvars)
	if key == "" {
		return out
	}
	parts := strings.Split(key, ",")
	for i := 0; i < len(parts) && i < nvars; i++ {
		out[i], _ = strconv.Atoi(parts[i])
	}
	return out
}

func (p *ratPoly) setExp(exps []int, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		delete(p.terms, monoKey(exps))
		return
	}
	p.terms[monoKey(exps)] = new(big.Rat).Set(c)
}

func (p *ratPoly) addExp(exps []int, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		return
	}
	k := monoKey(exps)
	if cur, ok := p.terms[k]; ok {
		sum := new(big.Rat).Add(cur, c)
		if sum.Sign() == 0 {
			delete(p.terms, k)
		} else {
			p.terms[k] = sum
		}
		return
	}
	p.terms[k] = new(big.Rat).Set(c)
}

func (p *ratPoly) clone() *ratPoly {
	out := newRatPoly(p.vars)
	for k, c := range p.terms {
		out.terms[k] = new(big.Rat).Set(c)
	}
	return out
}

func (p *ratPoly) add(q *ratPoly) *ratPoly {
	out := p.clone()
	for k, c := range q.terms {
		if cur, ok := out.terms[k]; ok {
			sum := new(big.Rat).Add(cur, c)
			if sum.Sign() == 0 {
				delete(out.terms, k)
			} else {
				out.terms[k] = sum
			}
		} else {
			out.terms[k] = new(big.Rat).Set(c)
		}
	}
	return out
}

func (p *ratPoly) sub(q *ratPoly) *ratPoly {
	out := p.clone()
	for k, c := range q.terms {
		if cur, ok := out.terms[k]; ok {
			diff := new(big.Rat).Sub(cur, c)
			if diff.Sign() == 0 {
				delete(out.terms, k)
			} else {
				out.terms[k] = diff
			}
		} else {
			out.terms[k] = new(big.Rat).Neg(c)
		}
	}
	return out
}

func (p *ratPoly) neg() *ratPoly {
	out := newRatPoly(p.vars)
	for k, c := range p.terms {
		out.terms[k] = new(big.Rat).Neg(c)
	}
	return out
}

func (p *ratPoly) mul(q *ratPoly) *ratPoly {
	out := newRatPoly(p.vars)
	nv := len(p.vars)
	for k1, c1 := range p.terms {
		e1 := parseMonoKey(k1, nv)
		for k2, c2 := range q.terms {
			e2 := parseMonoKey(k2, nv)
			e := make([]int, nv)
			for i := 0; i < nv; i++ {
				e[i] = e1[i] + e2[i]
			}
			prod := new(big.Rat).Mul(c1, c2)
			out.addExp(e, prod)
		}
	}
	return out
}

func (p *ratPoly) totalDegree() int {
	maxD := 0
	nv := len(p.vars)
	for k := range p.terms {
		exps := parseMonoKey(k, nv)
		d := 0
		for _, e := range exps {
			d += e
		}
		if d > maxD {
			maxD = d
		}
	}
	return maxD
}

func (p *ratPoly) eval(vals []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	nv := len(p.vars)
	for k, c := range p.terms {
		exps := parseMonoKey(k, nv)
		term := new(big.Rat).Set(c)
		for i, e := range exps {
			for j := 0; j < e; j++ {
				term.Mul(term, vals[i])
			}
		}
		sum.Add(sum, term)
	}
	return sum
}

// format emits a canonical expression compatible with internal/kernel's RuleSOS parser.
func (p *ratPoly) format() string {
	if len(p.terms) == 0 {
		return "0"
	}
	type item struct {
		exps []int
		deg  int
		key  string
		c    *big.Rat
	}
	nv := len(p.vars)
	items := make([]item, 0, len(p.terms))
	for k, c := range p.terms {
		exps := parseMonoKey(k, nv)
		d := 0
		for _, e := range exps {
			d += e
		}
		items = append(items, item{exps: exps, deg: d, key: k, c: c})
	}
	sort.Slice(items, func(i, j int) bool {
		if items[i].deg != items[j].deg {
			return items[i].deg > items[j].deg
		}
		for idx := 0; idx < nv; idx++ {
			if items[i].exps[idx] != items[j].exps[idx] {
				return items[i].exps[idx] > items[j].exps[idx]
			}
		}
		return items[i].key < items[j].key
	})

	var sb strings.Builder
	for idx, it := range items {
		neg := it.c.Sign() < 0
		absC := new(big.Rat).Abs(it.c)
		if idx == 0 {
			if neg {
				sb.WriteByte('-')
			}
		} else {
			if neg {
				sb.WriteString(" - ")
			} else {
				sb.WriteString(" + ")
			}
		}
		var monoParts []string
		for vi, e := range it.exps {
			if e == 1 {
				monoParts = append(monoParts, p.vars[vi])
			} else if e > 1 {
				monoParts = append(monoParts, fmt.Sprintf("%s^%d", p.vars[vi], e))
			}
		}
		isOne := absC.Cmp(big.NewRat(1, 1)) == 0
		coeffStr := absC.RatString()
		if strings.Contains(coeffStr, "/") {
			coeffStr = "(" + coeffStr + ")"
		}
		if len(monoParts) == 0 {
			sb.WriteString(absC.RatString())
		} else if isOne {
			sb.WriteString(strings.Join(monoParts, "*"))
		} else {
			sb.WriteString(coeffStr)
			sb.WriteByte('*')
			sb.WriteString(strings.Join(monoParts, "*"))
		}
	}
	return sb.String()
}

// ============================================================================
// Recursive-descent parser for polynomial expressions over Q
// ============================================================================

type pTokKind int

const (
	ptEOF pTokKind = iota
	ptNum
	ptIdent
	ptPlus
	ptMinus
	ptMul
	ptDiv
	ptPow
	ptLParen
	ptRParen
)

type pTok struct {
	kind pTokKind
	text string
}

func tokenizePoly(src string) ([]pTok, error) {
	var toks []pTok
	for i := 0; i < len(src); {
		ch := rune(src[i])
		if unicode.IsSpace(ch) {
			i++
			continue
		}
		switch ch {
		case '+':
			toks = append(toks, pTok{ptPlus, "+"})
			i++
		case '-':
			toks = append(toks, pTok{ptMinus, "-"})
			i++
		case '*':
			toks = append(toks, pTok{ptMul, "*"})
			i++
		case '/':
			toks = append(toks, pTok{ptDiv, "/"})
			i++
		case '^':
			toks = append(toks, pTok{ptPow, "^"})
			i++
		case '(':
			toks = append(toks, pTok{ptLParen, "("})
			i++
		case ')':
			toks = append(toks, pTok{ptRParen, ")"})
			i++
		default:
			if unicode.IsDigit(ch) || ch == '.' {
				j := i
				for j < len(src) && (unicode.IsDigit(rune(src[j])) || src[j] == '.') {
					j++
				}
				toks = append(toks, pTok{ptNum, src[i:j]})
				i = j
			} else if unicode.IsLetter(ch) || ch == '_' {
				j := i
				for j < len(src) && (unicode.IsLetter(rune(src[j])) || unicode.IsDigit(rune(src[j])) || src[j] == '_') {
					j++
				}
				toks = append(toks, pTok{ptIdent, src[i:j]})
				i = j
			} else {
				return nil, fmt.Errorf("unexpected character %q in polynomial %q", ch, src)
			}
		}
	}
	toks = append(toks, pTok{ptEOF, ""})
	return toks, nil
}

type polyParser struct {
	toks   []pTok
	pos    int
	vars   []string
	varIdx map[string]int
}

func parseRatPoly(src string, vars []string) (*ratPoly, error) {
	toks, err := tokenizePoly(src)
	if err != nil {
		return nil, err
	}
	vIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		vIdx[v] = i
	}
	pp := &polyParser{toks: toks, vars: vars, varIdx: vIdx}
	p, err := pp.parseAdd()
	if err != nil {
		return nil, err
	}
	if pp.peek().kind != ptEOF {
		return nil, fmt.Errorf("unexpected token %q in polynomial %q", pp.peek().text, src)
	}
	return p, nil
}

func (pp *polyParser) peek() pTok { return pp.toks[pp.pos] }
func (pp *polyParser) next() pTok { t := pp.toks[pp.pos]; pp.pos++; return t }

func (pp *polyParser) parseAdd() (*ratPoly, error) {
	lhs, err := pp.parseMul()
	if err != nil {
		return nil, err
	}
	for {
		switch pp.peek().kind {
		case ptPlus:
			pp.next()
			rhs, err := pp.parseMul()
			if err != nil {
				return nil, err
			}
			lhs = lhs.add(rhs)
		case ptMinus:
			pp.next()
			rhs, err := pp.parseMul()
			if err != nil {
				return nil, err
			}
			lhs = lhs.sub(rhs)
		default:
			return lhs, nil
		}
	}
}

func (pp *polyParser) parseMul() (*ratPoly, error) {
	lhs, err := pp.parseUnary()
	if err != nil {
		return nil, err
	}
	for {
		switch pp.peek().kind {
		case ptMul:
			pp.next()
			rhs, err := pp.parseUnary()
			if err != nil {
				return nil, err
			}
			lhs = lhs.mul(rhs)
		case ptDiv:
			pp.next()
			rhs, err := pp.parseUnary()
			if err != nil {
				return nil, err
			}
			if len(rhs.terms) != 1 {
				return nil, fmt.Errorf("only constant rational division is supported in polynomials")
			}
			c, ok := rhs.terms[monoKey(make([]int, len(pp.vars)))]
			if !ok || c.Sign() == 0 {
				return nil, fmt.Errorf("division by non-constant or zero in polynomial")
			}
			inv := new(big.Rat).Inv(c)
			lhs = lhs.mul(newRatPolyConst(pp.vars, inv))
		default:
			return lhs, nil
		}
	}
}

func (pp *polyParser) parseUnary() (*ratPoly, error) {
	if pp.peek().kind == ptPlus {
		pp.next()
		return pp.parseUnary()
	}
	if pp.peek().kind == ptMinus {
		pp.next()
		p, err := pp.parseUnary()
		if err != nil {
			return nil, err
		}
		return p.neg(), nil
	}
	return pp.parsePow()
}

func (pp *polyParser) parsePow() (*ratPoly, error) {
	base, err := pp.parseAtom()
	if err != nil {
		return nil, err
	}
	if pp.peek().kind == ptPow {
		pp.next()
		tok := pp.next()
		if tok.kind != ptNum {
			return nil, fmt.Errorf("expected non-negative integer exponent, got %q", tok.text)
		}
		exp, err := strconv.Atoi(tok.text)
		if err != nil || exp < 0 || exp > 12 {
			return nil, fmt.Errorf("unsupported polynomial exponent %q", tok.text)
		}
		res := newRatPolyConst(pp.vars, big.NewRat(1, 1))
		for i := 0; i < exp; i++ {
			res = res.mul(base)
		}
		return res, nil
	}
	return base, nil
}

func (pp *polyParser) parseAtom() (*ratPoly, error) {
	t := pp.next()
	switch t.kind {
	case ptNum:
		r, ok := new(big.Rat).SetString(t.text)
		if !ok {
			return nil, fmt.Errorf("invalid rational literal %q", t.text)
		}
		return newRatPolyConst(pp.vars, r), nil
	case ptIdent:
		idx, ok := pp.varIdx[t.text]
		if !ok {
			return nil, fmt.Errorf("undeclared variable %q", t.text)
		}
		p := newRatPoly(pp.vars)
		e := make([]int, len(pp.vars))
		e[idx] = 1
		p.setExp(e, big.NewRat(1, 1))
		return p, nil
	case ptLParen:
		p, err := pp.parseAdd()
		if err != nil {
			return nil, err
		}
		if pp.next().kind != ptRParen {
			return nil, fmt.Errorf("missing closing parenthesis in polynomial")
		}
		return p, nil
	default:
		return nil, fmt.Errorf("unexpected token %q in polynomial", t.text)
	}
}

// ============================================================================
// Exact Rational Gram Matrix LDL^T Factorization & SOS Synthesis
// ============================================================================

// buildMonomialBasis returns all distinct monomials of total degree <= maxDeg over nvars.
func buildMonomialBasis(nvars, maxDeg int) [][]int {
	if nvars == 0 {
		return [][]int{{}}
	}
	var basis [][]int
	cur := make([]int, nvars)
	var gen func(idx, rem int)
	gen = func(idx, rem int) {
		if idx == nvars-1 {
			cur[idx] = rem
			cp := make([]int, nvars)
			copy(cp, cur)
			basis = append(basis, cp)
			return
		}
		for e := 0; e <= rem; e++ {
			cur[idx] = e
			gen(idx+1, rem-e)
		}
	}
	for d := 0; d <= maxDeg; d++ {
		gen(0, d)
	}
	return basis
}

func addExps(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		out[i] = a[i] + b[i]
	}
	return out
}

// exactLDLT factors a symmetric rational matrix Q = L * diag(D) * L^T where
// L is unit lower triangular (with 0 below zero pivots). Returns ok=true iff
// Q is positive semidefinite (all D[i] >= 0 and zero pivots have zero columns).
func exactLDLT(Q [][]*big.Rat) (L [][]*big.Rat, D []*big.Rat, ok bool) {
	n := len(Q)
	A := make([][]*big.Rat, n)
	L = make([][]*big.Rat, n)
	D = make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		A[i] = make([]*big.Rat, n)
		L[i] = make([]*big.Rat, n)
		D[i] = new(big.Rat)
		for j := 0; j < n; j++ {
			A[i][j] = new(big.Rat).Set(Q[i][j])
			if i == j {
				L[i][j] = big.NewRat(1, 1)
			} else {
				L[i][j] = new(big.Rat)
			}
		}
	}

	for k := 0; k < n; k++ {
		piv := A[k][k]
		if piv.Sign() < 0 {
			return nil, nil, false
		}
		if piv.Sign() == 0 {
			for i := k + 1; i < n; i++ {
				if A[i][k].Sign() != 0 {
					return nil, nil, false
				}
			}
			D[k] = new(big.Rat)
			continue
		}
		D[k] = new(big.Rat).Set(piv)
		for i := k + 1; i < n; i++ {
			if A[i][k].Sign() == 0 {
				continue
			}
			lik := new(big.Rat).Quo(A[i][k], piv)
			L[i][k] = lik
		}
		for i := k + 1; i < n; i++ {
			if L[i][k].Sign() == 0 {
				continue
			}
			for j := i; j < n; j++ {
				if L[j][k].Sign() == 0 {
					continue
				}
				// A[i][j] -= L[i][k] * D[k] * L[j][k]
				dec := new(big.Rat).Mul(L[i][k], D[k])
				dec.Mul(dec, L[j][k])
				A[i][j].Sub(A[i][j], dec)
				if i != j {
					A[j][i].Set(A[i][j])
				}
			}
		}
	}
	return L, D, true
}

// gramToSOSTerms extracts kernel.SOSTerm values from a verified PSD LDL^T factorization
// of Q such that v^T Q v = sum_k D[k] * (sum_i L[i][k] * v[i])^2.
func gramToSOSTerms(vars []string, basis [][]int, L [][]*big.Rat, D []*big.Rat) []kernel.SOSTerm {
	n := len(basis)
	var terms []kernel.SOSTerm
	for k := 0; k < n; k++ {
		if D[k].Sign() <= 0 {
			continue
		}
		q := newRatPoly(vars)
		for i := k; i < n; i++ {
			if L[i][k].Sign() != 0 {
				q.addExp(basis[i], L[i][k])
			}
		}
		if len(q.terms) == 0 {
			continue
		}
		terms = append(terms, kernel.SOSTerm{
			Coeff: D[k].RatString(),
			Poly:  q.format(),
		})
	}
	return terms
}

// synthesizeGramSOS tries to find a PSD Gram matrix Q for target = p - L over basis.
type gramPair struct {
	i, j int
}

type gramConstraint struct {
	key   string
	pairs []gramPair
}

func buildGramConstraints(basis [][]int) []gramConstraint {
	byKey := make(map[string][]gramPair)
	for i := 0; i < len(basis); i++ {
		for j := i; j < len(basis); j++ {
			k := monoKey(addExps(basis[i], basis[j]))
			byKey[k] = append(byKey[k], gramPair{i: i, j: j})
		}
	}
	keys := make([]string, 0, len(byKey))
	for k := range byKey {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]gramConstraint, len(keys))
	for idx, k := range keys {
		out[idx] = gramConstraint{key: k, pairs: byKey[k]}
	}
	return out
}

func assembleGram(n int, target *ratPoly, constraints []gramConstraint, freeVals map[[2]int]*big.Rat) ([][]*big.Rat, bool) {
	Q := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		Q[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			Q[i][j] = new(big.Rat)
		}
	}
	// Every target monomial must be covered by the Gram basis.
	covered := make(map[string]bool, len(constraints))
	for _, gc := range constraints {
		covered[gc.key] = true
		rhs := new(big.Rat)
		if c, ok := target.terms[gc.key]; ok {
			rhs.Set(c)
		}
		// All pairs except the first are free parameters; the first absorbs the residual.
		used := new(big.Rat)
		for pi := 1; pi < len(gc.pairs); pi++ {
			pr := gc.pairs[pi]
			val := new(big.Rat)
			if fv, ok := freeVals[[2]int{pr.i, pr.j}]; ok {
				val.Set(fv)
			}
			Q[pr.i][pr.j].Set(val)
			Q[pr.j][pr.i].Set(val)
			if pr.i == pr.j {
				used.Add(used, val)
			} else {
				two := new(big.Rat).Mul(val, big.NewRat(2, 1))
				used.Add(used, two)
			}
		}
		lead := gc.pairs[0]
		rem := new(big.Rat).Sub(rhs, used)
		if lead.i == lead.j {
			Q[lead.i][lead.j].Set(rem)
		} else {
			half := new(big.Rat).Quo(rem, big.NewRat(2, 1))
			Q[lead.i][lead.j].Set(half)
			Q[lead.j][lead.i].Set(half)
		}
	}
	for k := range target.terms {
		if !covered[k] {
			return nil, false
		}
	}
	return Q, true
}

func collectFreePairs(constraints []gramConstraint) [][2]int {
	var free [][2]int
	for _, gc := range constraints {
		for pi := 1; pi < len(gc.pairs); pi++ {
			free = append(free, [2]int{gc.pairs[pi].i, gc.pairs[pi].j})
		}
	}
	return free
}

// trySynthesizeForBound attempts to find a PSD Gram matrix Q for p - lb = v^T Q v.
func trySynthesizeForBound(p *ratPoly, lb *big.Rat, basis [][]int, constraints []gramConstraint, freePairs [][2]int) ([]kernel.SOSTerm, bool) {
	target := p.sub(newRatPolyConst(p.vars, lb))
	n := len(basis)
	freeVals := make(map[[2]int]*big.Rat, len(freePairs))

	testParams := func(vals map[[2]int]*big.Rat) ([]kernel.SOSTerm, bool) {
		Q, ok := assembleGram(n, target, constraints, vals)
		if !ok {
			return nil, false
		}
		L, D, ok := exactLDLT(Q)
		if !ok {
			return nil, false
		}
		return gramToSOSTerms(p.vars, basis, L, D), true
	}

	// Fast path 1: all free parameters = 0.
	if terms, ok := testParams(freeVals); ok {
		return terms, true
	}
	if len(freePairs) == 0 {
		return nil, false
	}

	// Fast path 1b: if target(0) == 0 (i.e. Q[0][0] == 0 for constant monomial 1),
	// then PSD strictly forces Q[0][j] == 0 for every basis element j > 0.
	// Propagate that exact linear equality to set colliding degree-2 free parameters
	// (e.g., x^2 = 2*(1*x^2) + x^2 => Q[x,x] = c(x^2), x*y = 2*(1*xy) + 2*(x*y) => Q[x,y] = c(xy)/2)!
	constKey := monoKey(make([]int, len(p.vars)))
	if target.terms[constKey] == nil || target.terms[constKey].Sign() == 0 {
		forced := make(map[[2]int]*big.Rat)
		for _, gc := range constraints {
			if len(gc.pairs) >= 2 && gc.pairs[0].i == 0 && gc.pairs[0].j != 0 {
				tc := new(big.Rat)
				if v, ok := target.terms[gc.key]; ok {
					tc.Set(v)
				}
				pr := gc.pairs[1]
				if pr.i == pr.j {
					forced[[2]int{pr.i, pr.j}] = tc
				} else {
					forced[[2]int{pr.i, pr.j}] = new(big.Rat).Quo(tc, big.NewRat(2, 1))
				}
			}
		}
		if len(forced) > 0 {
			for k, v := range forced {
				freeVals[k] = v
			}
			if terms, ok := testParams(freeVals); ok {
				return terms, true
			}
			// Keep forced values as baseline during subsequent search!
		}
	}

	// Fast path 2: for univariate quartic (exactly 1 free param λ), test rational
	// candidates including exact midpoint bounds from diagonal positivity!
	// Also works as a single-parameter sweep for multi-parameter systems.
	candInts := []int{0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 8, -8, 10, -10, 12, -12}
	var cands []*big.Rat
	for _, a := range candInts {
		cands = append(cands, big.NewRat(int64(a), 1))
	}
	for _, b := range []int64{2, 3, 4} {
		for _, a := range []int64{1, -1, 3, -3, 5, -5} {
			cands = append(cands, big.NewRat(a, b))
		}
	}

	// If single free parameter, also check diagonal-balanced values derived from target coeffs.
	if len(freePairs) == 1 && len(p.vars) == 1 && p.totalDegree() == 4 {
		c0 := target.terms[monoKey([]int{0})]
		c4 := target.terms[monoKey([]int{4})]
		if c0 != nil && c4 != nil && c0.Sign() >= 0 && c4.Sign() >= 0 {
			// Try exact sqrt-like rational approximations of sqrt(c0 * c4) and -sqrt(c0 * c4).
			prod := new(big.Rat).Mul(c0, c4)
			f, _ := prod.Float64()
			if f >= 0 {
				approx := int64(f + 0.5)
				for k := int64(-4); k <= 4; k++ {
					v := approx + k
					if v >= 0 {
						cands = append(cands, big.NewRat(v, 1), big.NewRat(-v, 1))
					}
				}
			}
		}
		c2 := target.terms[monoKey([]int{2})]
		if c2 != nil {
			half := new(big.Rat).Quo(c2, big.NewRat(2, 1))
			cands = append(cands, half, new(big.Rat).Quo(c2, big.NewRat(4, 1)), new(big.Rat).Quo(c2, big.NewRat(6, 1)))
		}
	}

	// Special heuristic: try splitting colliding monomials evenly (e.g., for x^2*y^2 shared
	// between (x^2, y^2) and (xy, xy), setting off-diag = -c/2 or 0 or c/2!).
	for _, gc := range constraints {
		if len(gc.pairs) < 2 {
			continue
		}
		tc := target.terms[gc.key]
		if tc == nil {
			continue
		}
		// Try putting fraction of tc into each free pair
		for _, pr := range gc.pairs[1:] {
			key := [2]int{pr.i, pr.j}
			for _, denom := range []int64{1, 2, 3, 4} {
				v := new(big.Rat).Quo(tc, big.NewRat(denom, 1))
				freeVals[key] = v
				if terms, ok := testParams(freeVals); ok {
					return terms, true
				}
				freeVals[key] = new(big.Rat).Neg(v)
				if terms, ok := testParams(freeVals); ok {
					return terms, true
				}
			}
			delete(freeVals, key)
		}
	}

	// Coordinate search / greedy descent over each free parameter independently.
	for _, pr := range freePairs {
		for _, cv := range cands {
			freeVals[pr] = cv
			if terms, ok := testParams(freeVals); ok {
				return terms, true
			}
		}
		delete(freeVals, pr)
	}

	// 2-parameter grid for small systems (up to 4 free params).
	if len(freePairs) >= 2 && len(freePairs) <= 6 {
		small := []*big.Rat{
			big.NewRat(0, 1),
			big.NewRat(-1, 1),
			big.NewRat(1, 1),
			big.NewRat(-2, 1),
			big.NewRat(2, 1),
			big.NewRat(-1, 2),
			big.NewRat(1, 2),
		}
		// Try setting all pairs of distinct free parameters simultaneously.
		for a := 0; a < len(freePairs); a++ {
			for b := a + 1; b < len(freePairs); b++ {
				for _, va := range small {
					freeVals[freePairs[a]] = va
					for _, vb := range small {
						freeVals[freePairs[b]] = vb
						if terms, ok := testParams(freeVals); ok {
							return terms, true
						}
					}
				}
				delete(freeVals, freePairs[a])
				delete(freeVals, freePairs[b])
			}
		}
	}

	// Uniform parameter sweep: try setting every free param to the same candidate value.
	if len(freePairs) >= 2 {
		for _, cv := range []*big.Rat{big.NewRat(-1, 1), big.NewRat(1, 1), big.NewRat(-1, 2), big.NewRat(1, 2), big.NewRat(-2, 1), big.NewRat(2, 1)} {
			for _, pr := range freePairs {
				freeVals[pr] = cv
			}
			if terms, ok := testParams(freeVals); ok {
				return terms, true
			}
		}
	}

	// Exact rational coordinate relaxation on the minimum diagonal pivot / negative pivot.
	// Try to make Q PSD by iteratively nudging each free parameter using Gram diagonal slack.
	if len(freePairs) >= 1 && len(freePairs) <= 12 {
		cur := make(map[[2]int]*big.Rat, len(freePairs))
		for _, pr := range freePairs {
			cur[pr] = new(big.Rat)
		}
		// Score measures how close Q is to PSD via principal minor / LDLT progress.
		scoreGram := func(vals map[[2]int]*big.Rat) int64 {
			Q, ok := assembleGram(n, target, constraints, vals)
			if !ok {
				return -1e12
			}
			var score int64
			for i := 0; i < n; i++ {
				f, _ := Q[i][i].Float64()
				if f < 0 {
					score -= int64((-f)*1000) + 100
				}
			}
			return score
		}
		bestScore := scoreGram(cur)
		deltas := []*big.Rat{big.NewRat(-4, 1), big.NewRat(-2, 1), big.NewRat(-1, 1), big.NewRat(-1, 2), big.NewRat(1, 2), big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(4, 1)}
		for round := 0; round < 3; round++ {
			improved := false
			for _, pr := range freePairs {
				orig := new(big.Rat).Set(cur[pr])
				bestV := orig
				for _, d := range deltas {
					cand := new(big.Rat).Add(orig, d)
					cur[pr] = cand
					if terms, ok := testParams(cur); ok {
						return terms, true
					}
					sc := scoreGram(cur)
					if sc > bestScore {
						bestScore = sc
						bestV = cand
						improved = true
					}
				}
				cur[pr] = bestV
			}
			if !improved {
				break
			}
		}
	}

	return nil, false
}

// findSOSCounterexample searches a small exact rational grid for p(x) < lb.
func findSOSCounterexample(p *ratPoly, lb *big.Rat) (map[string]string, *big.Rat, bool) {
	nv := len(p.vars)
	if nv == 0 || nv > 4 {
		return nil, nil, false
	}
	grid := []*big.Rat{
		big.NewRat(0, 1),
		big.NewRat(1, 1),
		big.NewRat(-1, 1),
		big.NewRat(2, 1),
		big.NewRat(-2, 1),
		big.NewRat(1, 2),
		big.NewRat(-1, 2),
		big.NewRat(3, 1),
		big.NewRat(-3, 1),
	}
	if nv >= 3 {
		grid = grid[:5]
	}
	assign := make([]*big.Rat, nv)
	var dfs func(idx int) (map[string]string, *big.Rat, bool)
	dfs = func(idx int) (map[string]string, *big.Rat, bool) {
		if idx == nv {
			val := p.eval(assign)
			if val.Cmp(lb) < 0 {
				wit := make(map[string]string, nv)
				for i, v := range p.vars {
					wit[v] = assign[i].RatString()
				}
				return wit, val, true
			}
			return nil, nil, false
		}
		for _, g := range grid {
			assign[idx] = g
			if wit, val, ok := dfs(idx + 1); ok {
				return wit, val, true
			}
		}
		return nil, nil, false
	}
	return dfs(0)
}

// estimateGridMin returns the minimum exact rational value of p on a small grid.
func estimateGridMin(p *ratPoly) *big.Rat {
	nv := len(p.vars)
	if nv == 0 {
		if c, ok := p.terms[""]; ok {
			return new(big.Rat).Set(c)
		}
		return new(big.Rat)
	}
	grid := []*big.Rat{
		big.NewRat(0, 1),
		big.NewRat(1, 1),
		big.NewRat(-1, 1),
		big.NewRat(2, 1),
		big.NewRat(-2, 1),
		big.NewRat(3, 1),
		big.NewRat(-3, 1),
		big.NewRat(1, 2),
		big.NewRat(-1, 2),
	}
	if nv >= 3 {
		grid = grid[:5]
	}
	assign := make([]*big.Rat, nv)
	var best *big.Rat
	var dfs func(idx int)
	dfs = func(idx int) {
		if idx == nv {
			v := p.eval(assign)
			if best == nil || v.Cmp(best) < 0 {
				best = v
			}
			return
		}
		for _, g := range grid {
			assign[idx] = g
			dfs(idx + 1)
		}
	}
	dfs(0)
	if best == nil {
		return new(big.Rat)
	}
	return best
}

// SynthesizeSOS autonomously discovers an exact rational lower bound (when
// lbRaw is "" or "auto") and exact rational SOS decomposition p - L = sum c_i q_i^2,
// or finds an exact rational counterexample when lbRaw is violated.
func SynthesizeSOS(polyRaw, lbRaw string, vars []string) sosSynthResult {
	if len(vars) == 0 {
		vars = extractVars(polyRaw)
	}
	p, err := parseRatPoly(polyRaw, vars)
	if err != nil {
		return sosSynthResult{vars: vars, reason: fmt.Sprintf("parse polynomial: %v", err)}
	}
	deg := p.totalDegree()
	if deg%2 != 0 {
		return sosSynthResult{
			vars:   vars,
			reason: fmt.Sprintf("odd-degree polynomial (deg=%d) is unbounded below on R^n", deg),
		}
	}
	halfDeg := deg / 2
	basis := buildMonomialBasis(len(vars), halfDeg)
	constraints := buildGramConstraints(basis)
	freePairs := collectFreePairs(constraints)

	lbTrim := strings.ToLower(strings.TrimSpace(lbRaw))
	if lbTrim == "auto" {
		est := estimateGridMin(p)
		// Start from the estimated grid minimum (exact rational) and step down if needed.
		candidates := []*big.Rat{
			new(big.Rat).Set(est),
		}
		// Floor integer and nearby downward rational relaxations.
		ef, _ := est.Float64()
		fl := int64(ef)
		if big.NewRat(fl, 1).Cmp(est) > 0 {
			fl--
		}
		for _, shift := range []int64{0, -1, -2, -4, -8} {
			candidates = append(candidates, big.NewRat(fl+shift, 1))
		}
		// Also try 0 if positive minimum wasn't tight.
		if est.Sign() > 0 {
			candidates = append(candidates, big.NewRat(0, 1))
		}
		for _, lb := range candidates {
			if terms, ok := trySynthesizeForBound(p, lb, basis, constraints, freePairs); ok {
				return sosSynthResult{
					found:      true,
					lowerBound: lb,
					terms:      terms,
					vars:       vars,
					reason:     fmt.Sprintf("autonomously synthesized exact Q-SOS lower bound %s (%d squares)", lb.RatString(), len(terms)),
				}
			}
		}
		return sosSynthResult{
			vars:   vars,
			reason: fmt.Sprintf("no exact rational Gram-SOS decomposition found down to %s", candidates[len(candidates)-1].RatString()),
		}
	}

	if lbTrim == "" {
		lbTrim = "0"
	}
	lb, ok := new(big.Rat).SetString(lbTrim)
	if !ok {
		return sosSynthResult{vars: vars, reason: fmt.Sprintf("invalid rational lower_bound %q", lbRaw)}
	}

	// 1. First test for an exact rational counterexample p(x) < lb.
	if wit, val, found := findSOSCounterexample(p, lb); found {
		return sosSynthResult{
			refuted:    true,
			lowerBound: lb,
			witness:    wit,
			vars:       vars,
			reason:     fmt.Sprintf("refuted by exact rational counterexample %v: p = %s < %s", wit, val.RatString(), lb.RatString()),
		}
	}

	// 2. Synthesize exact rational SOS decomposition p - lb = sum c_i q_i^2.
	if terms, ok := trySynthesizeForBound(p, lb, basis, constraints, freePairs); ok {
		return sosSynthResult{
			found:      true,
			lowerBound: lb,
			terms:      terms,
			vars:       vars,
			reason:     fmt.Sprintf("autonomously synthesized exact Q-SOS decomposition (%d squares) for >= %s", len(terms), lb.RatString()),
		}
	}

	return sosSynthResult{
		vars:   vars,
		reason: "no counterexample found on small grid and Gram-SOS synthesis did not converge within rational search budget",
	}
}

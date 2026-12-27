package vade

import (
	"fmt"
	"math"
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

	// Symmetry-orbit reduced Gram affine space + Dykstra alternating-projection
	// SDP + Polyak λ_min supergradient + continued-fraction exact rational rounding.
	if n <= 18 {
		if terms, ok := tryOrbitSDPSOS(target, basis); ok {
			return terms, true
		}
	}

	return nil, false
}

// ============================================================================
// Homogeneous Newton-Polytope Basis & Symmetry-Orbit SDP + Rational Rounding
// ============================================================================

// buildNewtonPolytopeBasis builds a sound, tight monomial basis for target by
// intersecting the exact total-degree half-interval [minDeg/2, maxDeg/2] with
// the per-variable half bounding box [minE_j/2, maxE_j/2] (Reznick's Newton
// Polytope Theorem). For homogeneous degree-2d polynomials, this yields ONLY
// exact degree-d monomials (never degrees 0..d-1). Returns ok=false if any
// extreme degree is odd (mathematically impossible to be SOS over R^n).
func buildNewtonPolytopeBasis(target *ratPoly, maxBasis int) ([][]int, bool) {
	nv := len(target.vars)
	if len(target.terms) == 0 {
		return [][]int{make([]int, nv)}, true
	}
	minDeg := -1
	maxDeg := 0
	minE := make([]int, nv)
	maxE := make([]int, nv)
	first := true
	for k, c := range target.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		d := 0
		for i, e := range exps {
			d += e
			if first {
				minE[i] = e
				maxE[i] = e
			} else {
				if e < minE[i] {
					minE[i] = e
				}
				if e > maxE[i] {
					maxE[i] = e
				}
			}
		}
		if first || d < minDeg {
			minDeg = d
		}
		if d > maxDeg {
			maxDeg = d
		}
		first = false
	}
	if first {
		return [][]int{make([]int, nv)}, true
	}
	if minDeg%2 != 0 || maxDeg%2 != 0 {
		return nil, false
	}
	loE := make([]int, nv)
	hiE := make([]int, nv)
	for i := 0; i < nv; i++ {
		if minE[i]%2 != 0 || maxE[i]%2 != 0 {
			return nil, false
		}
		loE[i] = minE[i] / 2
		hiE[i] = maxE[i] / 2
	}
	halfMin := minDeg / 2
	halfMax := maxDeg / 2

	if nv == 0 {
		return [][]int{{}}, true
	}

	var basis [][]int
	cur := make([]int, nv)
	exceeded := false
	var gen func(idx, rem int)
	gen = func(idx, rem int) {
		if exceeded {
			return
		}
		if idx == nv-1 {
			if rem >= loE[idx] && rem <= hiE[idx] {
				cur[idx] = rem
				cp := make([]int, nv)
				copy(cp, cur)
				basis = append(basis, cp)
				if maxBasis > 0 && len(basis) > maxBasis {
					exceeded = true
				}
			}
			return
		}
		// Prune using remaining per-variable bounds.
		remLo, remHi := 0, 0
		for j := idx + 1; j < nv; j++ {
			remLo += loE[j]
			remHi += hiE[j]
		}
		eStart := loE[idx]
		if rem-remHi > eStart {
			eStart = rem - remHi
		}
		eEnd := hiE[idx]
		if rem-remLo < eEnd {
			eEnd = rem - remLo
		}
		for e := eStart; e <= eEnd; e++ {
			cur[idx] = e
			gen(idx+1, rem-e)
			if exceeded {
				return
			}
		}
	}
	for d := halfMin; d <= halfMax; d++ {
		gen(0, d)
		if exceeded {
			return nil, false
		}
	}
	if len(basis) == 0 {
		return nil, false
	}
	return basis, true
}

func verifySOSTermsExact(target *ratPoly, terms []kernel.SOSTerm) bool {
	if len(target.terms) == 0 {
		return true
	}
	if len(terms) == 0 {
		return false
	}
	sum := newRatPoly(target.vars)
	for _, t := range terms {
		c, ok := new(big.Rat).SetString(t.Coeff)
		if !ok || c.Sign() <= 0 {
			return false
		}
		q, err := parseRatPoly(t.Poly, target.vars)
		if err != nil {
			return false
		}
		sq := q.mul(q)
		sum = sum.add(sq.mul(newRatPolyConst(target.vars, c)))
	}
	return len(target.sub(sum).terms) == 0
}

func permLeavesPolyInvariant(p *ratPoly, perm []int) bool {
	nv := len(p.vars)
	expsBuf := make([]int, nv)
	for k, c := range p.terms {
		exps := parseMonoKey(k, nv)
		for i := 0; i < nv; i++ {
			expsBuf[i] = exps[perm[i]]
		}
		c2, ok := p.terms[monoKey(expsBuf)]
		if !ok || c.Cmp(c2) != 0 {
			return false
		}
	}
	return true
}

func detectSignSymmetries(p *ratPoly) []uint64 {
	nv := len(p.vars)
	if nv == 0 || nv > 6 {
		// For nv > 6, still check single-variable sign flips and global flip.
		var masks []uint64
		if nv <= 60 {
			checkMask := func(mask uint64) bool {
				for k := range p.terms {
					exps := parseMonoKey(k, nv)
					par := 0
					for i, e := range exps {
						if (mask&(1<<uint(i))) != 0 && (e&1) != 0 {
							par ^= 1
						}
					}
					if par != 0 {
						return false
					}
				}
				return true
			}
			for i := 0; i < nv; i++ {
				m := uint64(1) << uint(i)
				if checkMask(m) {
					masks = append(masks, m)
				}
			}
			all := (uint64(1) << uint(nv)) - 1
			if checkMask(all) {
				masks = append(masks, all)
			}
		}
		return masks
	}

	// Precompute parity bitmasks of every nonzero term in p.
	termMasks := make([]uint64, 0, len(p.terms))
	for k := range p.terms {
		exps := parseMonoKey(k, nv)
		var tm uint64
		for i, e := range exps {
			if (e & 1) != 0 {
				tm |= 1 << uint(i)
			}
		}
		termMasks = append(termMasks, tm)
	}

	total := uint64(1) << uint(nv)
	var valid []uint64
	for mask := uint64(1); mask < total; mask++ {
		ok := true
		for _, tm := range termMasks {
			// Count bits in (mask & tm) mod 2.
			x := mask & tm
			par := 0
			for x != 0 {
				x &= x - 1
				par ^= 1
			}
			if par != 0 {
				ok = false
				break
			}
		}
		if ok {
			valid = append(valid, mask)
		}
	}
	return valid
}

func detectPermSymmetries(p *ratPoly) [][]int {
	nv := len(p.vars)
	id := make([]int, nv)
	for i := 0; i < nv; i++ {
		id[i] = i
	}
	if nv <= 1 {
		return [][]int{id}
	}

	if nv <= 5 {
		// Enumerate all n! <= 120 permutations cleanly.
		var perms [][]int
		cur := make([]int, nv)
		used := make([]bool, nv)
		var gen func(depth int)
		gen = func(depth int) {
			if depth == nv {
				if permLeavesPolyInvariant(p, cur) {
					cp := make([]int, nv)
					copy(cp, cur)
					perms = append(perms, cp)
				}
				return
			}
			for i := 0; i < nv; i++ {
				if used[i] {
					continue
				}
				used[i] = true
				cur[depth] = i
				gen(depth + 1)
				used[i] = false
			}
		}
		gen(0)
		if len(perms) == 0 {
			return [][]int{id}
		}
		return perms
	}

	// For nv >= 6: test standard generators (swaps, cyclic shift, reflection)
	// and close under composition up to 120 elements.
	permKey := func(a []int) string {
		var sb strings.Builder
		for i, v := range a {
			if i > 0 {
				sb.WriteByte(',')
			}
			sb.WriteString(strconv.Itoa(v))
		}
		return sb.String()
	}
	var gens [][]int
	for i := 0; i < nv; i++ {
		for j := i + 1; j < nv; j++ {
			sw := append([]int(nil), id...)
			sw[i], sw[j] = sw[j], sw[i]
			if permLeavesPolyInvariant(p, sw) {
				gens = append(gens, sw)
			}
		}
	}
	cyc := make([]int, nv)
	for i := 0; i < nv; i++ {
		cyc[i] = (i + 1) % nv
	}
	if permLeavesPolyInvariant(p, cyc) {
		gens = append(gens, cyc)
	}
	if len(gens) == 0 {
		return [][]int{id}
	}
	group := [][]int{id}
	seen := map[string]bool{permKey(id): true}
	for head := 0; head < len(group) && len(group) < 120; head++ {
		g := group[head]
		for _, gen := range gens {
			comp := make([]int, nv)
			for i := 0; i < nv; i++ {
				comp[i] = g[gen[i]]
			}
			k := permKey(comp)
			if !seen[k] {
				seen[k] = true
				group = append(group, comp)
				if len(group) >= 120 {
					break
				}
			}
		}
	}
	return group
}

type orbitGramSpace struct {
	n       int
	k       int            // number of free orbit parameters
	q0      [][]*big.Rat   // particular symmetric Gram matrix
	fMats   [][][]*big.Rat // nullspace symmetric basis matrices F_0..F_{k-1}
	freeRep [][2]int       // representative entry (r, c) where Q(t)[r][c] == t[idx]
}

// pruneZeroDiagBasis losslessly removes basis monomials b_i whose Gram diagonal
// entry Q[i][i] is mathematically forced to 0: if target has coefficient 0 at
// 2*b_i and no other active unordered pair (j <= k, (j,k) != (i,i)) satisfies
// b_j + b_k == 2*b_i, then v^T Q v = target forces Q[i][i] = 0, which by PSD
// forces the entire row and column i of Q to be identically 0. Iterates to a
// fixed point and returns ok=false if any uniquely-determined diagonal is < 0.
func pruneZeroDiagBasis(target *ratPoly, basis [][]int) ([][]int, bool) {
	if len(basis) == 0 {
		return nil, false
	}
	nv := len(target.vars)
	active := make([][]int, len(basis))
	copy(active, basis)
	twoBuf := make([]int, nv)
	for {
		m := len(active)
		if m == 0 {
			return nil, false
		}
		counts := make(map[string]int, m*(m+1)/2)
		for i := 0; i < m; i++ {
			for j := i; j < m; j++ {
				k := monoKey(addExps(active[i], active[j]))
				counts[k]++
			}
		}
		changed := false
		next := make([][]int, 0, m)
		for i := 0; i < m; i++ {
			for d := 0; d < nv; d++ {
				twoBuf[d] = 2 * active[i][d]
			}
			k := monoKey(twoBuf)
			if counts[k] == 1 {
				c := target.terms[k]
				if c != nil && c.Sign() < 0 {
					return nil, false
				}
				if c == nil || c.Sign() == 0 {
					changed = true
					continue
				}
			}
			next = append(next, active[i])
		}
		active = next
		if !changed {
			return active, true
		}
	}
}

// buildOrbitGramAffineSpace builds the exact rational affine space of
// G-invariant (permutation + sign-flip) symmetric Gram matrices Q satisfying
// v^T Q v = target over basis.
func buildOrbitGramAffineSpace(target *ratPoly, basis [][]int) (*orbitGramSpace, bool) {
	m := len(basis)
	nv := len(target.vars)
	if m == 0 {
		return nil, false
	}

	basisIdx := make(map[string]int, m)
	for i, b := range basis {
		basisIdx[monoKey(b)] = i
	}

	signMasks := detectSignSymmetries(target)
	permGroup := detectPermSymmetries(target)

	// Filter permGroup to those that preserve the chosen basis.
	var basisPerms [][]int
	permBuf := make([]int, nv)
	for _, perm := range permGroup {
		bp := make([]int, m)
		ok := true
		for i, b := range basis {
			for j := 0; j < nv; j++ {
				permBuf[j] = b[perm[j]]
			}
			idx, exists := basisIdx[monoKey(permBuf)]
			if !exists {
				ok = false
				break
			}
			bp[i] = idx
		}
		if ok {
			basisPerms = append(basisPerms, bp)
		}
	}
	if len(basisPerms) == 0 {
		id := make([]int, m)
		for i := 0; i < m; i++ {
			id[i] = i
		}
		basisPerms = [][]int{id}
	}

	// Compute sign character signature for each basis element.
	signChars := make([]string, m)
	for i, b := range basis {
		var bm uint64
		for j, e := range b {
			if (e & 1) != 0 {
				bm |= 1 << uint(j)
			}
		}
		var sb strings.Builder
		for _, sm := range signMasks {
			x := bm & sm
			par := 0
			for x != 0 {
				x &= x - 1
				par ^= 1
			}
			if par != 0 {
				sb.WriteByte('1')
			} else {
				sb.WriteByte('0')
			}
		}
		signChars[i] = sb.String()
	}

	// Partition unordered pairs (i <= j) into orbits; pairs with mismatched sign
	// characters are forced to 0 (orbit = -1).
	pairOrbit := make([][]int, m)
	for i := 0; i < m; i++ {
		pairOrbit[i] = make([]int, m)
		for j := 0; j < m; j++ {
			pairOrbit[i][j] = -1
		}
	}
	orbitMap := make(map[[2]int]int)
	var orbitReps [][2]int
	for i := 0; i < m; i++ {
		for j := i; j < m; j++ {
			if signChars[i] != signChars[j] {
				continue
			}
			best := [2]int{i, j}
			for _, bp := range basisPerms {
				a, b := bp[i], bp[j]
				if a > b {
					a, b = b, a
				}
				if a < best[0] || (a == best[0] && b < best[1]) {
					best = [2]int{a, b}
				}
			}
			oid, ok := orbitMap[best]
			if !ok {
				oid = len(orbitReps)
				orbitMap[best] = oid
				orbitReps = append(orbitReps, best)
			}
			pairOrbit[i][j] = oid
			pairOrbit[j][i] = oid
		}
	}
	numOrbits := len(orbitReps)
	if numOrbits == 0 {
		return nil, false
	}

	// Collect polynomial matching equations per monomial key.
	eqCoeffs := make(map[string]map[int]int64)
	for i := 0; i < m; i++ {
		for j := i; j < m; j++ {
			oid := pairOrbit[i][j]
			if oid < 0 {
				continue
			}
			k := monoKey(addExps(basis[i], basis[j]))
			row, ok := eqCoeffs[k]
			if !ok {
				row = make(map[int]int64)
				eqCoeffs[k] = row
			}
			if i == j {
				row[oid] += 1
			} else {
				row[oid] += 2
			}
		}
	}
	// Every nonzero target monomial must be covered.
	for k, c := range target.terms {
		if c != nil && c.Sign() != 0 {
			if _, ok := eqCoeffs[k]; !ok {
				return nil, false
			}
		}
	}

	// Build sorted unique rows for exact rational RREF.
	keys := make([]string, 0, len(eqCoeffs))
	for k := range eqCoeffs {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	// Deduplicate identical linear equations (orbit-symmetric monomials yield same row).
	seenRow := make(map[string]bool, len(keys))
	var mat [][]*big.Rat
	for _, k := range keys {
		rc := eqCoeffs[k]
		rhs := new(big.Rat)
		if tc, ok := target.terms[k]; ok && tc != nil {
			rhs.Set(tc)
		}
		// Build canonical signature for deduplication.
		var sig strings.Builder
		for o := 0; o < numOrbits; o++ {
			if v := rc[o]; v != 0 {
				fmt.Fprintf(&sig, "%d:%d;", o, v)
			}
		}
		sig.WriteByte('=')
		sig.WriteString(rhs.RatString())
		s := sig.String()
		if seenRow[s] {
			continue
		}
		seenRow[s] = true

		row := make([]*big.Rat, numOrbits+1)
		for o := 0; o < numOrbits; o++ {
			row[o] = big.NewRat(rc[o], 1)
		}
		row[numOrbits] = rhs
		mat = append(mat, row)
	}

	// Exact Zero-Point Facial Reduction (lossless SDP reduction):
	// For any rational point x* with target(x*) == 0, every PSD Gram matrix Q
	// satisfying v^T Q v = target MUST satisfy v(x*)^T Q v(x*) = 0 <=> Q v(x*) = 0.
	// Adding Q v(x*) = 0 eliminates tangent/rank-deficient zero-interior directions
	// cleanly in exact rational arithmetic before SDP!
	if nv > 0 && nv <= 6 {
		var testPts [][]*big.Rat
		addPt := func(ints []int64) {
			pt := make([]*big.Rat, nv)
			for i, v := range ints {
				pt[i] = big.NewRat(v, 1)
			}
			testPts = append(testPts, pt)
		}
		// Diagonal points: (1,...,1), (-1,...,-1), (1,-1,1,-1,...)
		ones := make([]int64, nv)
		negOnes := make([]int64, nv)
		alt := make([]int64, nv)
		for i := 0; i < nv; i++ {
			ones[i] = 1
			negOnes[i] = -1
			if i%2 == 0 {
				alt[i] = 1
			} else {
				alt[i] = -1
			}
		}
		addPt(ones)
		addPt(negOnes)
		if nv >= 2 {
			addPt(alt)
		}
		// All nonzero binary points {0, 1}^n for nv <= 5.
		if nv <= 5 {
			lim := 1 << uint(nv)
			for mask := 1; mask < lim; mask++ {
				if mask == lim-1 {
					continue // already added (1,...,1)
				}
				pt := make([]int64, nv)
				for i := 0; i < nv; i++ {
					if (mask & (1 << uint(i))) != 0 {
						pt[i] = 1
					}
				}
				addPt(pt)
			}
		}
		// Signed 2-sparse points e_i - e_j.
		for i := 0; i < nv; i++ {
			for j := i + 1; j < nv; j++ {
				pt := make([]int64, nv)
				pt[i] = 1
				pt[j] = -1
				addPt(pt)
			}
		}
		// Full sign orthant points {-1, 1}^nv for nv <= 3.
		if nv <= 3 {
			lim := 1 << uint(nv)
			for mask := 1; mask < lim-1; mask++ {
				pt := make([]int64, nv)
				for i := 0; i < nv; i++ {
					if (mask & (1 << uint(i))) != 0 {
						pt[i] = -1
					} else {
						pt[i] = 1
					}
				}
				addPt(pt)
			}
		}

		facialAdded := 0
		maxFacial := 2 * numOrbits
		for _, pt := range testPts {
			val := target.eval(pt)
			if val.Sign() < 0 {
				// Strict negative evaluation proves target is NOT SOS!
				return nil, false
			}
			if val.Sign() != 0 {
				continue
			}
			// Evaluate basis vector v(pt).
			vEval := make([]*big.Rat, m)
			allZero := true
			for i, b := range basis {
				prod := big.NewRat(1, 1)
				for j, e := range b {
					for t := 0; t < e; t++ {
						prod.Mul(prod, pt[j])
					}
				}
				vEval[i] = prod
				if prod.Sign() != 0 {
					allZero = false
				}
			}
			if allZero {
				continue
			}
			for i := 0; i < m && facialAdded < maxFacial; i++ {
				row := make([]*big.Rat, numOrbits+1)
				for o := 0; o <= numOrbits; o++ {
					row[o] = new(big.Rat)
				}
				nonZero := false
				for j := 0; j < m; j++ {
					oid := pairOrbit[i][j]
					if oid < 0 || vEval[j].Sign() == 0 {
						continue
					}
					row[oid].Add(row[oid], vEval[j])
					nonZero = true
				}
				if !nonZero {
					continue
				}
				var sig strings.Builder
				hasAny := false
				for o := 0; o < numOrbits; o++ {
					if row[o].Sign() != 0 {
						hasAny = true
						fmt.Fprintf(&sig, "%d:%s;", o, row[o].RatString())
					}
				}
				if !hasAny {
					continue
				}
				sig.WriteString("=0")
				s := sig.String()
				if seenRow[s] {
					continue
				}
				seenRow[s] = true
				mat = append(mat, row)
				facialAdded++
			}
		}
	}

	// Exact rational Gauss-Jordan elimination (RREF) on mat (rows x (numOrbits+1)).
	numRows := len(mat)
	pivColOfRow := make([]int, numRows)
	for i := range pivColOfRow {
		pivColOfRow[i] = -1
	}
	isPivotCol := make([]bool, numOrbits)
	r := 0
	for col := 0; col < numOrbits && r < numRows; col++ {
		piv := -1
		for i := r; i < numRows; i++ {
			if mat[i][col].Sign() != 0 {
				piv = i
				break
			}
		}
		if piv == -1 {
			continue
		}
		mat[r], mat[piv] = mat[piv], mat[r]
		inv := new(big.Rat).Inv(mat[r][col])
		for j := col; j <= numOrbits; j++ {
			if mat[r][j].Sign() != 0 {
				mat[r][j].Mul(mat[r][j], inv)
			}
		}
		for i := 0; i < numRows; i++ {
			if i == r || mat[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(mat[i][col])
			for j := col; j <= numOrbits; j++ {
				if mat[r][j].Sign() != 0 {
					sub := new(big.Rat).Mul(factor, mat[r][j])
					mat[i][j].Sub(mat[i][j], sub)
				}
			}
		}
		pivColOfRow[r] = col
		isPivotCol[col] = true
		r++
	}
	rank := r
	// Check consistency: remaining rows must have 0 RHS.
	for i := rank; i < numRows; i++ {
		if mat[i][numOrbits].Sign() != 0 {
			return nil, false
		}
	}

	var freeCols []int
	for col := 0; col < numOrbits; col++ {
		if !isPivotCol[col] {
			freeCols = append(freeCols, col)
		}
	}
	K := len(freeCols)

	// Reconstruct orbit vector x0 (freeCols = 0) and nullspace vectors V_0..V_{K-1}.
	orbitVecToMat := func(vec []*big.Rat) [][]*big.Rat {
		Q := make([][]*big.Rat, m)
		for i := 0; i < m; i++ {
			Q[i] = make([]*big.Rat, m)
			for j := 0; j < m; j++ {
				oid := pairOrbit[i][j]
				if oid < 0 {
					Q[i][j] = new(big.Rat)
				} else {
					Q[i][j] = new(big.Rat).Set(vec[oid])
				}
			}
		}
		return Q
	}

	x0 := make([]*big.Rat, numOrbits)
	for o := 0; o < numOrbits; o++ {
		x0[o] = new(big.Rat)
	}
	for i := 0; i < rank; i++ {
		x0[pivColOfRow[i]] = new(big.Rat).Set(mat[i][numOrbits])
	}
	q0 := orbitVecToMat(x0)

	fMats := make([][][]*big.Rat, K)
	freeRep := make([][2]int, K)
	for fi, fcol := range freeCols {
		v := make([]*big.Rat, numOrbits)
		for o := 0; o < numOrbits; o++ {
			v[o] = new(big.Rat)
		}
		v[fcol] = big.NewRat(1, 1)
		for i := 0; i < rank; i++ {
			if mat[i][fcol].Sign() != 0 {
				v[pivColOfRow[i]] = new(big.Rat).Neg(mat[i][fcol])
			}
		}
		fMats[fi] = orbitVecToMat(v)
		freeRep[fi] = orbitReps[fcol]
	}

	return &orbitGramSpace{
		n:       m,
		k:       K,
		q0:      q0,
		fMats:   fMats,
		freeRep: freeRep,
	}, true
}

// jacobiEigenSym computes all eigenvalues and orthonormal eigenvectors (columns
// of evecs) of a symmetric float64 matrix A using cyclic/max-offdiag Jacobi
// rotations (pure Go stdlib, accurate to ~1e-14).
func jacobiEigenSym(A [][]float64) (evals []float64, evecs [][]float64) {
	m := len(A)
	a := make([][]float64, m)
	v := make([][]float64, m)
	scale := 0.0
	for i := 0; i < m; i++ {
		a[i] = make([]float64, m)
		v[i] = make([]float64, m)
		v[i][i] = 1.0
		for j := 0; j < m; j++ {
			a[i][j] = 0.5 * (A[i][j] + A[j][i])
			if av := math.Abs(a[i][j]); av > scale {
				scale = av
			}
		}
	}
	if scale < 1.0 {
		scale = 1.0
	}
	tol := 1e-14 * scale
	maxRot := 50 * m * m
	if maxRot < 60 {
		maxRot = 60
	}

	for rot := 0; rot < maxRot; rot++ {
		p, q := 0, 1
		maxOff := 0.0
		for i := 0; i < m; i++ {
			for j := i + 1; j < m; j++ {
				if av := math.Abs(a[i][j]); av > maxOff {
					maxOff = av
					p, q = i, j
				}
			}
		}
		if maxOff <= tol {
			break
		}
		apq := a[p][q]
		diff := a[q][q] - a[p][p]
		var t float64
		if math.Abs(apq) < 1e-30*math.Abs(diff) {
			t = apq / diff
		} else {
			tau := diff / (2.0 * apq)
			if tau >= 0 {
				t = 1.0 / (tau + math.Sqrt(1.0+tau*tau))
			} else {
				t = -1.0 / (-tau + math.Sqrt(1.0+tau*tau))
			}
		}
		c := 1.0 / math.Sqrt(1.0+t*t)
		s := t * c

		a[p][p] -= t * apq
		a[q][q] += t * apq
		a[p][q] = 0.0
		a[q][p] = 0.0

		for k := 0; k < m; k++ {
			if k == p || k == q {
				continue
			}
			akp, akq := a[k][p], a[k][q]
			a[k][p] = c*akp - s*akq
			a[p][k] = a[k][p]
			a[k][q] = s*akp + c*akq
			a[q][k] = a[k][q]
		}
		for k := 0; k < m; k++ {
			vkp, vkq := v[k][p], v[k][q]
			v[k][p] = c*vkp - s*vkq
			v[k][q] = s*vkp + c*vkq
		}
	}

	evals = make([]float64, m)
	for i := 0; i < m; i++ {
		evals[i] = a[i][i]
	}
	return evals, v
}

// bestRatApprox returns the exact rational approximation to x with denominator
// <= maxDen via continued fractions (including semi-convergent clamping).
func bestRatApprox(x float64, maxDen int64) *big.Rat {
	if math.IsNaN(x) || math.IsInf(x, 0) || math.Abs(x) > 1e9 {
		return new(big.Rat)
	}
	neg := x < 0
	if neg {
		x = -x
	}
	if maxDen <= 1 {
		n := int64(math.Round(x))
		if neg {
			n = -n
		}
		return big.NewRat(n, 1)
	}

	// Fast snap for near-integers.
	if math.Abs(x-math.Round(x)) < 1e-11 {
		n := int64(math.Round(x))
		if neg {
			n = -n
		}
		return big.NewRat(n, 1)
	}

	var p0, q0 int64 = 0, 1
	var p1, q1 int64 = 1, 0
	rem := x
	for iter := 0; iter < 40; iter++ {
		a := int64(math.Floor(rem))
		p2 := a*p1 + p0
		q2 := a*q1 + q0
		if q2 > maxDen {
			// Best admissible semi-convergent: largest k with k*q1 + q0 <= maxDen.
			k := (maxDen - q0) / q1
			if k >= 1 {
				ps := k*p1 + p0
				qs := k*q1 + q0
				errPrev := math.Abs(x - float64(p1)/float64(q1))
				errSemi := math.Abs(x - float64(ps)/float64(qs))
				if errSemi < errPrev {
					p1, q1 = ps, qs
				}
			}
			break
		}
		p0, q0 = p1, q1
		p1, q1 = p2, q2
		frac := rem - float64(a)
		if frac < 1e-12 {
			break
		}
		rem = 1.0 / frac
		if rem > 1e12 {
			break
		}
	}
	if q1 == 0 {
		q1 = 1
	}
	if neg {
		p1 = -p1
	}
	return big.NewRat(p1, q1)
}

func matFrobDot(A, B [][]float64) float64 {
	s := 0.0
	for i := range A {
		for j := range A[i] {
			s += A[i][j] * B[i][j]
		}
	}
	return s
}

func ratMatToFloat(Q [][]*big.Rat) [][]float64 {
	m := len(Q)
	out := make([][]float64, m)
	for i := 0; i < m; i++ {
		out[i] = make([]float64, m)
		for j := 0; j < m; j++ {
			f, _ := Q[i][j].Float64()
			out[i][j] = f
		}
	}
	return out
}

func evalRatGram(space *orbitGramSpace, params []*big.Rat) [][]*big.Rat {
	m := space.n
	Q := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		Q[i] = make([]*big.Rat, m)
		for j := 0; j < m; j++ {
			sum := new(big.Rat).Set(space.q0[i][j])
			for k := 0; k < space.k; k++ {
				if params[k].Sign() != 0 && space.fMats[k][i][j].Sign() != 0 {
					sum.Add(sum, new(big.Rat).Mul(params[k], space.fMats[k][i][j]))
				}
			}
			Q[i][j] = sum
		}
	}
	return Q
}

func evalFloatGram(q0 [][]float64, fMats [][][]float64, t []float64) [][]float64 {
	m := len(q0)
	Q := make([][]float64, m)
	for i := 0; i < m; i++ {
		Q[i] = make([]float64, m)
		copy(Q[i], q0[i])
	}
	for k, tk := range t {
		if tk == 0 {
			continue
		}
		fk := fMats[k]
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				Q[i][j] += tk * fk[i][j]
			}
		}
	}
	return Q
}

// tryOrbitSDPSOS finds an exact rational PSD Gram matrix in the symmetry-orbit
// affine space of target over basis via exact RREF, float64 Dykstra alternating
// projections + concave λ_min Polyak supergradient ascent, continued-fraction
// exact rational rounding, exact LDL^T verification, and exact polynomial check.
func tryOrbitSDPSOS(target *ratPoly, basis [][]int) ([]kernel.SOSTerm, bool) {
	pruned, okP := pruneZeroDiagBasis(target, basis)
	if !okP || len(pruned) == 0 {
		return nil, false
	}
	basis = pruned
	space, ok := buildOrbitGramAffineSpace(target, basis)
	if !ok {
		return nil, false
	}

	verifyRatParams := func(params []*big.Rat) ([]kernel.SOSTerm, bool) {
		Q := evalRatGram(space, params)
		L, D, okL := exactLDLT(Q)
		if !okL {
			return nil, false
		}
		terms := gramToSOSTerms(target.vars, basis, L, D)
		if !verifySOSTermsExact(target, terms) {
			return nil, false
		}
		return terms, true
	}

	// Fast check: particular solution Q_0 (t = 0).
	zeros := make([]*big.Rat, space.k)
	for i := range zeros {
		zeros[i] = new(big.Rat)
	}
	if terms, ok := verifyRatParams(zeros); ok {
		return terms, true
	}
	if space.k == 0 || space.k > 35 {
		return nil, false
	}

	tryRound := func(t []float64, exhaustive bool) ([]kernel.SOSTerm, bool) {
		params := make([]*big.Rat, space.k)
		// First try fixed common denominators D so all Gram entries share a single
		// denominator (avoiding LCM blowup like lcm(5,7,8)=280 during exact LDL^T).
		commonDens := []int64{1, 2, 3, 4, 5, 6, 8, 10, 12}
		if exhaustive {
			commonDens = append(commonDens, 16, 20, 24, 32, 64)
		}
		for _, D := range commonDens {
			df := float64(D)
			for i := 0; i < space.k; i++ {
				params[i] = big.NewRat(int64(math.Round(t[i]*df)), D)
			}
			if terms, ok := verifyRatParams(params); ok {
				return terms, true
			}
		}
		dens := []int64{1, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 60, 120}
		if exhaustive {
			dens = append(dens, 240, 480, 1000)
		}
		for _, maxDen := range dens {
			for i := 0; i < space.k; i++ {
				params[i] = bestRatApprox(t[i], maxDen)
			}
			if terms, ok := verifyRatParams(params); ok {
				return terms, true
			}
		}
		// For small K <= 3 on tight boundary solutions, test +/- 1/d neighbor grid.
		if exhaustive && space.k <= 3 {
			for _, d := range []int64{2, 3, 4, 6} {
				base := make([]*big.Rat, space.k)
				for i := 0; i < space.k; i++ {
					base[i] = bestRatApprox(t[i], d)
				}
				step := big.NewRat(1, d)
				shifts := []*big.Rat{big.NewRat(0, 1), step, new(big.Rat).Neg(step)}
				var dfs func(idx int) ([]kernel.SOSTerm, bool)
				dfs = func(idx int) ([]kernel.SOSTerm, bool) {
					if idx == space.k {
						return verifyRatParams(params)
					}
					for _, sh := range shifts {
						params[idx] = new(big.Rat).Add(base[idx], sh)
						if terms, ok := dfs(idx + 1); ok {
							return terms, true
						}
					}
					return nil, false
				}
				if terms, ok := dfs(0); ok {
					return terms, true
				}
			}
		}
		return nil, false
	}

	m := space.n
	q0F := ratMatToFloat(space.q0)
	fMatsF := make([][][]float64, space.k)
	for k := 0; k < space.k; k++ {
		fMatsF[k] = ratMatToFloat(space.fMats[k])
	}

	// Build Frobenius-orthonormal basis U_0..U_{uCount-1} of span(F_0..F_{K-1}).
	var uBasis [][][]float64
	for k := 0; k < space.k; k++ {
		u := make([][]float64, m)
		for i := 0; i < m; i++ {
			u[i] = make([]float64, m)
			copy(u[i], fMatsF[k][i])
		}
		for _, prev := range uBasis {
			dot := matFrobDot(u, prev)
			for i := 0; i < m; i++ {
				for j := 0; j < m; j++ {
					u[i][j] -= dot * prev[i][j]
				}
			}
		}
		norm := math.Sqrt(matFrobDot(u, u))
		if norm > 1e-12 {
			inv := 1.0 / norm
			for i := 0; i < m; i++ {
				for j := 0; j < m; j++ {
					u[i][j] *= inv
				}
			}
			uBasis = append(uBasis, u)
		}
	}

	projectAffine := func(W [][]float64) [][]float64 {
		diff := make([][]float64, m)
		for i := 0; i < m; i++ {
			diff[i] = make([]float64, m)
			for j := 0; j < m; j++ {
				diff[i][j] = W[i][j] - q0F[i][j]
			}
		}
		out := make([][]float64, m)
		for i := 0; i < m; i++ {
			out[i] = make([]float64, m)
			copy(out[i], q0F[i])
		}
		for _, u := range uBasis {
			dot := matFrobDot(diff, u)
			for i := 0; i < m; i++ {
				for j := 0; j < m; j++ {
					out[i][j] += dot * u[i][j]
				}
			}
		}
		return out
	}

	projectPSD := func(Y [][]float64) ([][]float64, float64) {
		evals, evecs := jacobiEigenSym(Y)
		minEv := evals[0]
		for _, ev := range evals {
			if ev < minEv {
				minEv = ev
			}
		}
		Z := make([][]float64, m)
		for i := 0; i < m; i++ {
			Z[i] = make([]float64, m)
		}
		for c := 0; c < m; c++ {
			if evals[c] <= 0 {
				continue
			}
			lam := evals[c]
			for i := 0; i < m; i++ {
				vi := lam * evecs[i][c]
				for j := i; j < m; j++ {
					Z[i][j] += vi * evecs[j][c]
				}
			}
		}
		for i := 0; i < m; i++ {
			for j := 0; j < i; j++ {
				Z[i][j] = Z[j][i]
			}
		}
		return Z, minEv
	}

	extractT := func(X [][]float64) []float64 {
		t := make([]float64, space.k)
		for k, rep := range space.freeRep {
			t[k] = X[rep[0]][rep[1]]
		}
		return t
	}

	// Fast 1D exact concave maximization when K == 1 (common after symmetry + facial reduction,
	// e.g. Cirtoaje cyclic quartic where K=2 drops to K=1 and unique optimum is on the boundary).
	if space.k == 1 {
		eval1D := func(x float64) (minEv, deriv float64) {
			Q := evalFloatGram(q0F, fMatsF, []float64{x})
			evals, evecs := jacobiEigenSym(Q)
			minIdx := 0
			for i := 1; i < m; i++ {
				if evals[i] < evals[minIdx] {
					minIdx = i
				}
			}
			fk := fMatsF[0]
			d := 0.0
			for i := 0; i < m; i++ {
				vi := evecs[i][minIdx]
				if vi == 0 {
					continue
				}
				rs := 0.0
				for j := 0; j < m; j++ {
					rs += fk[i][j] * evecs[j][minIdx]
				}
				d += vi * rs
			}
			return evals[minIdx], d
		}
		ev0, d0 := eval1D(0.0)
		if ev0 > -1e-9 {
			if terms, ok := tryRound([]float64{0.0}, true); ok {
				return terms, true
			}
		}
		if math.Abs(d0) > 1e-18 {
			dir := 1.0
			if d0 < 0 {
				dir = -1.0
			}
			lo, hi := 0.0, 0.0
			step := 1.0
			bracketed := false
			for i := 0; i < 40; i++ {
				cand := dir * step
				evC, dC := eval1D(cand)
				if evC > -1e-7 {
					if terms, ok := tryRound([]float64{cand}, false); ok {
						return terms, true
					}
				}
				if (dir > 0 && dC <= 0) || (dir < 0 && dC >= 0) {
					if dir > 0 {
						lo, hi = 0.0, cand
					} else {
						lo, hi = cand, 0.0
					}
					bracketed = true
					break
				}
				step *= 2.0
			}
			if bracketed {
				bestX := 0.5 * (lo + hi)
				bestEv := -1e30
				for iter := 0; iter < 65; iter++ {
					mid := 0.5 * (lo + hi)
					evM, dM := eval1D(mid)
					if evM > bestEv {
						bestEv = evM
						bestX = mid
					}
					if evM > 1e-6 {
						if terms, ok := tryRound([]float64{mid}, false); ok {
							return terms, true
						}
					}
					if dM > 0 {
						lo = mid
					} else if dM < 0 {
						hi = mid
					} else {
						bestX = mid
						bestEv = evM
						break
					}
					if hi-lo < 1e-14 {
						break
					}
				}
				if bestEv > -1e-6 {
					if terms, ok := tryRound([]float64{bestX}, true); ok {
						return terms, true
					}
				}
			}
		}
	}

	// Stage 1: Dykstra's alternating projection between affine space A and S_+^m.
	X := make([][]float64, m)
	P := make([][]float64, m)
	R := make([][]float64, m)
	for i := 0; i < m; i++ {
		X[i] = make([]float64, m)
		P[i] = make([]float64, m)
		R[i] = make([]float64, m)
		copy(X[i], q0F[i])
	}
	bestT := make([]float64, space.k)
	bestMinEv := -1e30

	for iter := 0; iter < 1500; iter++ {
		Y := make([][]float64, m)
		for i := 0; i < m; i++ {
			Y[i] = make([]float64, m)
			for j := 0; j < m; j++ {
				Y[i][j] = X[i][j] + P[i][j]
			}
		}
		Z, _ := projectPSD(Y)
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				P[i][j] = Y[i][j] - Z[i][j]
			}
		}
		W := make([][]float64, m)
		for i := 0; i < m; i++ {
			W[i] = make([]float64, m)
			for j := 0; j < m; j++ {
				W[i][j] = Z[i][j] + R[i][j]
			}
		}
		X = projectAffine(W)
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				R[i][j] = W[i][j] - X[i][j]
			}
		}

		if iter%25 == 24 || iter == 1499 {
			evals, _ := jacobiEigenSym(X)
			minEv := evals[0]
			for _, ev := range evals {
				if ev < minEv {
					minEv = ev
				}
			}
			tCur := extractT(X)
			if minEv > bestMinEv {
				bestMinEv = minEv
				copy(bestT, tCur)
			}
			if minEv > -1e-7 {
				if terms, ok := tryRound(tCur, false); ok {
					return terms, true
				}
				if minEv > -1e-10 {
					break
				}
			}
		}
	}

	if bestMinEv > -1e-5 {
		if terms, ok := tryRound(bestT, true); ok {
			return terms, true
		}
	}

	// Stage 2: Concave λ_min(Q(t)) Polyak supergradient ascent (pushes into
	// strict PSD interior when feasible, or tightly onto the feasible boundary).
	t := make([]float64, space.k)
	copy(t, bestT)
	g := make([]float64, space.k)
	for step := 0; step < 600; step++ {
		Q := evalFloatGram(q0F, fMatsF, t)
		evals, evecs := jacobiEigenSym(Q)
		minIdx := 0
		for i := 1; i < m; i++ {
			if evals[i] < evals[minIdx] {
				minIdx = i
			}
		}
		minEv := evals[minIdx]
		if minEv > bestMinEv {
			bestMinEv = minEv
			copy(bestT, t)
			if minEv > -1e-7 {
				if terms, ok := tryRound(t, false); ok {
					return terms, true
				}
			}
		}

		// Supergradient g_k = v_min^T F_k v_min.
		gNorm2 := 0.0
		for k := 0; k < space.k; k++ {
			fk := fMatsF[k]
			val := 0.0
			for i := 0; i < m; i++ {
				vi := evecs[i][minIdx]
				if vi == 0 {
					continue
				}
				rowSum := 0.0
				for j := 0; j < m; j++ {
					rowSum += fk[i][j] * evecs[j][minIdx]
				}
				val += vi * rowSum
			}
			g[k] = val
			gNorm2 += val * val
		}
		if gNorm2 < 1e-22 {
			break
		}
		var alpha float64
		if minEv < 0 {
			// Exact Polyak step toward f* >= 0 without boundary overshoot.
			alpha = (-minEv) / gNorm2
			if alpha > 2.0/math.Sqrt(gNorm2) {
				alpha = 2.0 / math.Sqrt(gNorm2)
			}
		} else {
			// Already PSD; nudge slightly deeper into interior for simpler rationals.
			alpha = (0.05 / (1.0 + float64(step)/20.0)) / math.Sqrt(gNorm2)
		}
		for k := 0; k < space.k; k++ {
			t[k] += alpha * g[k]
		}
		if step%30 == 29 && bestMinEv > -1e-6 {
			if terms, ok := tryRound(bestT, false); ok {
				return terms, true
			}
		}
	}

	if bestMinEv > -1e-4 {
		if terms, ok := tryRound(bestT, true); ok {
			return terms, true
		}
	}

	// Stage 3: Phase-I log-barrier Newton SDP + analytic center (quadratic
	// convergence for tight/asymmetric interior-feasible PSD Gram matrices).
	if space.k >= 1 && space.k <= 20 && m <= 18 {
		if terms, ok := tryBarrierNewtonSDPSOS(q0F, fMatsF, bestT, bestMinEv, tryRound); ok {
			return terms, true
		}
	}
	return nil, false
}

func choleskySPD(A [][]float64) ([][]float64, bool) {
	n := len(A)
	L := make([][]float64, n)
	for i := 0; i < n; i++ {
		L[i] = make([]float64, n)
		for j := 0; j <= i; j++ {
			s := A[i][j]
			for k := 0; k < j; k++ {
				s -= L[i][k] * L[j][k]
			}
			if i == j {
				if s <= 1e-15 {
					return nil, false
				}
				L[i][j] = math.Sqrt(s)
			} else {
				L[i][j] = s / L[j][j]
			}
		}
	}
	return L, true
}

func invFromCholesky(L [][]float64) [][]float64 {
	n := len(L)
	linv := make([][]float64, n)
	for i := 0; i < n; i++ {
		linv[i] = make([]float64, n)
		linv[i][i] = 1.0 / L[i][i]
		for j := 0; j < i; j++ {
			s := 0.0
			for k := j; k < i; k++ {
				s += L[i][k] * linv[k][j]
			}
			linv[i][j] = -s / L[i][i]
		}
	}
	inv := make([][]float64, n)
	for i := 0; i < n; i++ {
		inv[i] = make([]float64, n)
	}
	for i := 0; i < n; i++ {
		for j := i; j < n; j++ {
			s := 0.0
			for k := j; k < n; k++ {
				s += linv[k][i] * linv[k][j]
			}
			inv[i][j] = s
			inv[j][i] = s
		}
	}
	return inv
}

func solveLinearFloat(H [][]float64, rhs []float64) ([]float64, bool) {
	n := len(rhs)
	M := make([][]float64, n)
	for i := 0; i < n; i++ {
		M[i] = make([]float64, n+1)
		copy(M[i], H[i])
		M[i][n] = rhs[i]
	}
	for c := 0; c < n; c++ {
		piv := c
		best := math.Abs(M[c][c])
		for r := c + 1; r < n; r++ {
			if v := math.Abs(M[r][c]); v > best {
				best = v
				piv = r
			}
		}
		if best < 1e-18 {
			return nil, false
		}
		M[c], M[piv] = M[piv], M[c]
		d := M[c][c]
		for j := c; j <= n; j++ {
			M[c][j] /= d
		}
		for r := 0; r < n; r++ {
			if r == c {
				continue
			}
			f := M[r][c]
			if f == 0 {
				continue
			}
			for j := c; j <= n; j++ {
				M[r][j] -= f * M[c][j]
			}
		}
	}
	out := make([]float64, n)
	for i := 0; i < n; i++ {
		out[i] = M[i][n]
	}
	return out, true
}

func matMulFloat(A, B [][]float64) [][]float64 {
	n := len(A)
	C := make([][]float64, n)
	for i := 0; i < n; i++ {
		C[i] = make([]float64, n)
		for k := 0; k < n; k++ {
			aik := A[i][k]
			if aik == 0 {
				continue
			}
			for j := 0; j < n; j++ {
				C[i][j] += aik * B[k][j]
			}
		}
	}
	return C
}

func tryBarrierNewtonSDPSOS(q0F [][]float64, fMatsF [][][]float64, initT []float64, initMinEv float64, tryRound func([]float64, bool) ([]kernel.SOSTerm, bool)) ([]kernel.SOSTerm, bool) {
	m := len(q0F)
	k := len(fMatsF)
	dim := k + 1

	// Augment basis with identity matrix for slack variable s.
	fAug := make([][][]float64, dim)
	for i := 0; i < k; i++ {
		fAug[i] = fMatsF[i]
	}
	eye := make([][]float64, m)
	for i := 0; i < m; i++ {
		eye[i] = make([]float64, m)
		eye[i][i] = 1.0
	}
	fAug[k] = eye

	evalAug := func(x []float64) [][]float64 {
		Q := evalFloatGram(q0F, fMatsF, x[:k])
		s := x[k]
		for i := 0; i < m; i++ {
			Q[i][i] += s
		}
		return Q
	}

	x := make([]float64, dim)
	if len(initT) == k {
		copy(x, initT)
	}
	s0 := 2.0
	if initMinEv < 0 && -initMinEv+1.0 > s0 {
		s0 = -initMinEv + 1.0
	}
	x[k] = s0
	// Ensure strict initial feasibility.
	for attempt := 0; attempt < 20; attempt++ {
		if _, ok := choleskySPD(evalAug(x)); ok {
			break
		}
		x[k] = x[k]*2.0 + 1.0
	}
	if _, ok := choleskySPD(evalAug(x)); !ok {
		return nil, false
	}

	g := make([]float64, dim)
	negG := make([]float64, dim)
	H := make([][]float64, dim)
	for i := range H {
		H[i] = make([]float64, dim)
	}
	WF := make([][][]float64, dim)
	xn := make([]float64, dim)

	mus := []float64{1.0, 0.25, 0.05, 0.01, 0.002, 0.0005, 0.0001, 0.00002}
	for _, mu := range mus {
		for iter := 0; iter < 30; iter++ {
			Q := evalAug(x)
			L, okL := choleskySPD(Q)
			if !okL {
				break
			}
			W := invFromCholesky(L)
			logDet := 0.0
			for i := 0; i < m; i++ {
				logDet += 2.0 * math.Log(L[i][i])
			}
			f0 := x[k] - mu*logDet
			for a := 0; a < dim; a++ {
				WF[a] = matMulFloat(W, fAug[a])
				tr := 0.0
				for i := 0; i < m; i++ {
					tr += WF[a][i][i]
				}
				ga := -mu * tr
				if a == k {
					ga += 1.0
				}
				g[a] = ga
				negG[a] = -ga
			}
			for a := 0; a < dim; a++ {
				for b := a; b < dim; b++ {
					hab := mu * matFrobDot(WF[a], WF[b])
					H[a][b] = hab
					H[b][a] = hab
				}
				H[a][a] += 1e-12
			}
			dx, okS := solveLinearFloat(H, negG)
			if !okS {
				break
			}
			dec := 0.0
			for a := 0; a < dim; a++ {
				dec += g[a] * dx[a]
			}
			if dec >= -1e-11 {
				break
			}
			step := 1.0
			accepted := false
			for step > 1e-8 {
				for a := 0; a < dim; a++ {
					xn[a] = x[a] + step*dx[a]
				}
				if Ln, okN := choleskySPD(evalAug(xn)); okN {
					ldn := 0.0
					for i := 0; i < m; i++ {
						ldn += 2.0 * math.Log(Ln[i][i])
					}
					fv := xn[k] - mu*ldn
					if fv <= f0+1e-4*step*dec {
						copy(x, xn)
						accepted = true
						break
					}
				}
				step *= 0.5
			}
			if !accepted {
				break
			}
		}

		// Once slack < 0, try rounding immediately (and refine toward analytic center if needed).
		if x[k] < 0 {
			Q := evalFloatGram(q0F, fMatsF, x[:k])
			if _, okSPD := choleskySPD(Q); okSPD {
				if terms, okR := tryRound(x[:k], true); okR {
					return terms, true
				}
				// Phase-II analytic center inside {t : Q(t) > 0} for cleaner rationals.
				tc := make([]float64, k)
				copy(tc, x[:k])
				g2 := make([]float64, k)
				negG2 := make([]float64, k)
				H2 := make([][]float64, k)
				for i := range H2 {
					H2[i] = make([]float64, k)
				}
				WF2 := make([][][]float64, k)
				tn := make([]float64, k)
				for it2 := 0; it2 < 12; it2++ {
					Qc := evalFloatGram(q0F, fMatsF, tc)
					Lc, okLc := choleskySPD(Qc)
					if !okLc {
						break
					}
					Wc := invFromCholesky(Lc)
					ldc := 0.0
					for i := 0; i < m; i++ {
						ldc += 2.0 * math.Log(Lc[i][i])
					}
					f0c := -ldc
					for a := 0; a < k; a++ {
						WF2[a] = matMulFloat(Wc, fMatsF[a])
						tr := 0.0
						for i := 0; i < m; i++ {
							tr += WF2[a][i][i]
						}
						g2[a] = -tr
						negG2[a] = tr
					}
					for a := 0; a < k; a++ {
						for b := a; b < k; b++ {
							hab := matFrobDot(WF2[a], WF2[b])
							H2[a][b] = hab
							H2[b][a] = hab
						}
						H2[a][a] += 1e-12
					}
					dt, okSt := solveLinearFloat(H2, negG2)
					if !okSt {
						break
					}
					dec := 0.0
					for a := 0; a < k; a++ {
						dec += g2[a] * dt[a]
					}
					if dec >= -1e-9 {
						break
					}
					step := 1.0
					acc := false
					for step > 1e-8 {
						for a := 0; a < k; a++ {
							tn[a] = tc[a] + step*dt[a]
						}
						if Ln, okN := choleskySPD(evalFloatGram(q0F, fMatsF, tn)); okN {
							ldn := 0.0
							for i := 0; i < m; i++ {
								ldn += 2.0 * math.Log(Ln[i][i])
							}
							if -ldn <= f0c+1e-4*step*dec {
								copy(tc, tn)
								acc = true
								break
							}
						}
						step *= 0.5
					}
					if !acc {
						break
					}
					if terms, okR := tryRound(tc, true); okR {
						return terms, true
					}
				}
			}
		}
	}
	return nil, false
}

// isPolyHomogeneous reports whether all nonzero monomials of p share the same total degree.
func isPolyHomogeneous(p *ratPoly) bool {
	if len(p.terms) == 0 {
		return true
	}
	nv := len(p.vars)
	deg := -1
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		d := 0
		for _, e := range exps {
			d += e
		}
		if deg == -1 {
			deg = d
		} else if d != deg {
			return false
		}
	}
	return true
}

// synthesizeMultiplierSOS implements Artin / Reznick denominator-multiplier
// rational SOS synthesis for non-SOS nonnegative polynomials (e.g., Motzkin,
// Robinson, Choi-Lam forms). It searches quadratic SOS multipliers
// m = c + sum_{i in S} x_i^2 (with c in {0, 1}) such that m * target is an
// exact rational SOS, and whenever c == 0 ensures target restricted to
// {x_i = 0 : i in S} is nonnegative (all-nonneg even-power coefficients).
func synthesizeMultiplierSOS(target *ratPoly) (mult *ratPoly, hasConst bool, sqVarIdx []int, terms []kernel.SOSTerm, ok bool) {
	nv := len(target.vars)
	deg := target.totalDegree()
	if nv == 0 || nv > 4 || deg < 2 || deg > 6 || deg%2 != 0 {
		return nil, false, nil, nil, false
	}

	type cand struct {
		hc   bool
		idxs []int
	}
	all := make([]int, nv)
	for i := 0; i < nv; i++ {
		all[i] = i
	}
	var cands []cand
	if isPolyHomogeneous(target) {
		cands = append(cands, cand{hc: false, idxs: all})
		if nv >= 3 {
			for skip := nv - 1; skip >= 0; skip-- {
				sub := make([]int, 0, nv-1)
				for i := 0; i < nv; i++ {
					if i != skip {
						sub = append(sub, i)
					}
				}
				cands = append(cands, cand{hc: false, idxs: sub})
			}
		}
	} else {
		cands = append(cands, cand{hc: true, idxs: all})
		cands = append(cands, cand{hc: false, idxs: all})
	}

	for _, cd := range cands {
		if !cd.hc {
			// Verify face restriction target|_{x_i = 0 : i in cd.idxs} is trivially nonneg (even-power coeffs >= 0).
			inS := make(map[int]bool, len(cd.idxs))
			for _, idx := range cd.idxs {
				inS[idx] = true
			}
			faceOK := true
			for k, c := range target.terms {
				if c == nil || c.Sign() == 0 {
					continue
				}
				exps := parseMonoKey(k, nv)
				survives := true
				for _, idx := range cd.idxs {
					if exps[idx] > 0 {
						survives = false
						break
					}
				}
				if !survives {
					continue
				}
				if c.Sign() < 0 {
					faceOK = false
					break
				}
				for i, e := range exps {
					if !inS[i] && e%2 != 0 {
						faceOK = false
						break
					}
				}
				if !faceOK {
					break
				}
			}
			if !faceOK {
				continue
			}
		}

		m := newRatPoly(target.vars)
		if cd.hc {
			m.setExp(make([]int, nv), big.NewRat(1, 1))
		}
		for _, idx := range cd.idxs {
			e := make([]int, nv)
			e[idx] = 2
			m.setExp(e, big.NewRat(1, 1))
		}

		lifted := m.mul(target)
		npBasis, okNP := buildNewtonPolytopeBasis(lifted, 24)
		if !okNP || len(npBasis) == 0 {
			continue
		}
		pruned, okPr := pruneZeroDiagBasis(lifted, npBasis)
		if !okPr || len(pruned) == 0 {
			continue
		}
		if len(pruned) <= 18 {
			if ts, okS := tryOrbitSDPSOS(lifted, pruned); okS && len(ts) > 0 && verifySOSTermsExact(lifted, ts) {
				return m, cd.hc, cd.idxs, ts, true
			}
		}
	}
	return nil, false, nil, nil, false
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

	synthWithTightBasis := func(lb *big.Rat) ([]kernel.SOSTerm, bool) {
		target := p.sub(newRatPolyConst(vars, lb))
		if npBasis, okNP := buildNewtonPolytopeBasis(target, 20); okNP && len(npBasis) > 0 {
			constraints := buildGramConstraints(npBasis)
			freePairs := collectFreePairs(constraints)
			if terms, ok := trySynthesizeForBound(p, lb, npBasis, constraints, freePairs); ok {
				return terms, true
			}
		}
		// Fallback to full degree <= halfDeg basis when compact.
		if len(vars) <= 3 && halfDeg <= 2 {
			basis := buildMonomialBasis(len(vars), halfDeg)
			constraints := buildGramConstraints(basis)
			freePairs := collectFreePairs(constraints)
			if terms, ok := trySynthesizeForBound(p, lb, basis, constraints, freePairs); ok {
				return terms, true
			}
		}
		return nil, false
	}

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
			if terms, ok := synthWithTightBasis(lb); ok {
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
	if terms, ok := synthWithTightBasis(lb); ok {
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

// signedFourTermAMGM describes an exact identity
//
//	scale * p = (A - B)^2 + (C - D)^2 + 2*g*(u ∓ v)^2   (when g ≥ 0)
//	scale * p = (A + B)^2 + (C + D)^2 + 2*(-g)*(u ± v)^2 (when g ≤ 0)
//
// where A, B, C, D, g, u, v are monomials satisfying A*B = g*u^2, C*D = g*v^2,
// and g*u*v equals the cross monomial M.
type signedFourTermAMGM struct {
	scale   *big.Rat // positive rational multiplier such that scale*p = A^2+B^2+C^2+D^2 ± 4*M
	A, B    []int
	C, D    []int
	G, U, V []int
	negSign bool // true if target cross term is -4*M, false if +4*M
}

func matchSignedFourTermAMGM(p *ratPoly) (signedFourTermAMGM, bool) {
	if p == nil || len(p.terms) != 5 {
		return signedFourTermAMGM{}, false
	}
	nv := len(p.vars)
	type monoEntry struct {
		exps  []int
		coeff *big.Rat
	}
	var pos, neg []monoEntry
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		e := parseMonoKey(k, nv)
		if c.Sign() > 0 {
			pos = append(pos, monoEntry{exps: e, coeff: c})
		} else {
			neg = append(neg, monoEntry{exps: e, coeff: c})
		}
	}
	var sqEntries []monoEntry
	var cross monoEntry
	var negSign bool
	if len(pos) == 4 && len(neg) == 1 {
		sqEntries = pos
		cross = neg[0]
		negSign = true
	} else if len(pos) == 5 && len(neg) == 0 {
		// Find the single entry whose coefficient is 4x the other four equal entries.
		found := false
		for ci := 0; ci < 5; ci++ {
			var others []monoEntry
			for j := 0; j < 5; j++ {
				if j != ci {
					others = append(others, pos[j])
				}
			}
			c0 := others[0].coeff
			allEq := true
			for _, o := range others[1:] {
				if o.coeff.Cmp(c0) != 0 {
					allEq = false
					break
				}
			}
			fourC0 := new(big.Rat).Mul(c0, big.NewRat(4, 1))
			if allEq && pos[ci].coeff.Cmp(fourC0) == 0 {
				sqEntries = others
				cross = pos[ci]
				negSign = false
				found = true
				break
			}
		}
		if !found {
			return signedFourTermAMGM{}, false
		}
	} else {
		return signedFourTermAMGM{}, false
	}

	c0 := sqEntries[0].coeff
	if c0.Sign() <= 0 {
		return signedFourTermAMGM{}, false
	}
	for _, s := range sqEntries[1:] {
		if s.coeff.Cmp(c0) != 0 {
			return signedFourTermAMGM{}, false
		}
	}
	absCross := new(big.Rat).Abs(cross.coeff)
	fourC0 := new(big.Rat).Mul(c0, big.NewRat(4, 1))
	if absCross.Cmp(fourC0) != 0 {
		return signedFourTermAMGM{}, false
	}

	roots := make([][]int, 4)
	for i, s := range sqEntries {
		r := make([]int, nv)
		for j, ex := range s.exps {
			if ex%2 != 0 {
				return signedFourTermAMGM{}, false
			}
			r[j] = ex / 2
		}
		roots[i] = r
	}

	pairings := [3][4]int{
		{0, 1, 2, 3},
		{0, 2, 1, 3},
		{0, 3, 1, 2},
	}
	scale := new(big.Rat).Inv(c0)
	for _, pr := range pairings {
		A, B, C, D := roots[pr[0]], roots[pr[1]], roots[pr[2]], roots[pr[3]]
		g := make([]int, nv)
		u := make([]int, nv)
		v := make([]int, nv)
		ok := true
		for j := 0; j < nv; j++ {
			p1 := A[j] + B[j]
			p2 := C[j] + D[j]
			gj := p1
			if p2 < gj {
				gj = p2
			}
			d1 := p1 - gj
			d2 := p2 - gj
			if d1%2 != 0 || d2%2 != 0 {
				ok = false
				break
			}
			g[j] = gj
			u[j] = d1 / 2
			v[j] = d2 / 2
			if g[j]+u[j]+v[j] != cross.exps[j] {
				ok = false
				break
			}
		}
		if ok {
			return signedFourTermAMGM{
				scale:   scale,
				A:       A,
				B:       B,
				C:       C,
				D:       D,
				G:       g,
				U:       u,
				V:       v,
				negSign: negSign,
			}, true
		}
	}
	return signedFourTermAMGM{}, false
}

func formatMonomialExpr(vars []string, exps []int, varMap map[string]string) string {
	var parts []string
	for i, e := range exps {
		if e == 0 {
			continue
		}
		vn := vars[i]
		if varMap != nil {
			if mapped, ok := varMap[vn]; ok {
				vn = mapped
			}
		}
		switch e {
		case 1:
			parts = append(parts, vn)
		default:
			parts = append(parts, fmt.Sprintf("%s ^ %d", vn, e))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}

package sym

import (
	"container/heap"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// MonomialOrder specifies the admissible monomial ordering used by Buchberger's
// algorithm and polynomial division.
type MonomialOrder int

const (
	// OrderGrevlex is graded reverse lexicographic order (default).
	OrderGrevlex MonomialOrder = iota
	// OrderGrlex is graded lexicographic order.
	OrderGrlex
	// OrderLex is pure lexicographic order (useful for elimination).
	OrderLex
)

// String returns the canonical name of the monomial order.
func (o MonomialOrder) String() string {
	switch o {
	case OrderGrevlex:
		return "grevlex"
	case OrderGrlex:
		return "grlex"
	case OrderLex:
		return "lex"
	default:
		return fmt.Sprintf("order(%d)", int(o))
	}
}

// GrobnerOptions configures monomial order and DoS resource caps for
// ComputeGrobner and Nullstellensatz. Zero values use safe defaults.
type GrobnerOptions struct {
	Order     MonomialOrder
	MaxPairs  int
	MaxIters  int
	MaxDegree int
}

const (
	defaultGrobnerMaxPairs  = 20000
	defaultGrobnerMaxIters  = 10000
	defaultGrobnerMaxDegree = 64
)

func (o GrobnerOptions) normalize() (GrobnerOptions, error) {
	if o.Order != OrderGrevlex && o.Order != OrderGrlex && o.Order != OrderLex {
		return o, fmt.Errorf("sym: invalid monomial order %d", int(o.Order))
	}
	if o.MaxPairs < 0 || o.MaxIters < 0 || o.MaxDegree < 0 {
		return o, errors.New("sym: grobner options caps must be non-negative")
	}
	if o.MaxPairs == 0 {
		o.MaxPairs = defaultGrobnerMaxPairs
	}
	if o.MaxIters == 0 {
		o.MaxIters = defaultGrobnerMaxIters
	}
	if o.MaxDegree == 0 {
		o.MaxDegree = defaultGrobnerMaxDegree
	}
	return o, nil
}

// GrobnerBasis holds a monic reduced Gröbner basis over Q together with exact
// generator-space cofactor rows satisfying Basis[k] = Σ Cofactors[k][j] * Gens[j].
type GrobnerBasis struct {
	Order     MonomialOrder
	Vars      []string
	Gens      []Expr
	Basis     []Expr
	Cofactors [][]Expr

	basisPoly []gbPoly
	cofPoly   [][]gbPoly
}

// --- Internal fast ordered multivariate polynomial representation over Q ---

type gbTerm struct {
	exps  []int
	deg   int
	coeff *big.Rat
}

// gbPoly is a slice of gbTerm strictly sorted descending under a fixed MonomialOrder.
// The zero polynomial is represented by a nil or empty slice.
type gbPoly []gbTerm

func (p gbPoly) isZero() bool {
	return len(p) == 0
}

func (p gbPoly) totalDegree() int {
	best := -1
	for _, t := range p {
		if t.deg > best {
			best = t.deg
		}
	}
	return best
}

func (p gbPoly) isConst() bool {
	return len(p) == 1 && p[0].deg == 0
}

func (p gbPoly) clone() gbPoly {
	if len(p) == 0 {
		return nil
	}
	out := make(gbTermSlice, len(p))
	for i, t := range p {
		exps := make([]int, len(t.exps))
		copy(exps, t.exps)
		out[i] = gbTerm{
			exps:  exps,
			deg:   t.deg,
			coeff: cloneRat(t.coeff),
		}
	}
	return gbPoly(out)
}

type gbTermSlice = []gbTerm

func cmpMonom(a []int, degA int, b []int, degB int, order MonomialOrder) int {
	switch order {
	case OrderGrevlex:
		if degA != degB {
			if degA > degB {
				return 1
			}
			return -1
		}
		for i := len(a) - 1; i >= 0; i-- {
			if a[i] != b[i] {
				if a[i] < b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	case OrderGrlex:
		if degA != degB {
			if degA > degB {
				return 1
			}
			return -1
		}
		for i := 0; i < len(a); i++ {
			if a[i] != b[i] {
				if a[i] > b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	case OrderLex:
		for i := 0; i < len(a); i++ {
			if a[i] != b[i] {
				if a[i] > b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	default:
		return 0
	}
}

func gbScale(p gbPoly, c *big.Rat) gbPoly {
	if len(p) == 0 || c == nil || c.Sign() == 0 {
		return nil
	}
	out := make([]gbTerm, len(p))
	for i, t := range p {
		exps := make([]int, len(t.exps))
		copy(exps, t.exps)
		out[i] = gbTerm{
			exps:  exps,
			deg:   t.deg,
			coeff: new(big.Rat).Mul(t.coeff, c),
		}
	}
	return out
}

func gbNeg(p gbPoly) gbPoly {
	return gbScale(p, ratNeg1)
}

func gbConst(r *big.Rat, numVars int) gbPoly {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	exps := make([]int, numVars)
	return gbPoly{{exps: exps, deg: 0, coeff: cloneRat(r)}}
}

// gbSubMulTerm returns a - q*b, merging two strictly descending slices in linear time.
// For a + q*b, pass q with negated coefficient.
func gbSubMulTerm(a gbPoly, qExps []int, qDeg int, qCoeff *big.Rat, b gbPoly, order MonomialOrder) gbPoly {
	if len(b) == 0 || qCoeff == nil || qCoeff.Sign() == 0 {
		return a
	}
	numVars := len(qExps)
	if len(a) == 0 {
		out := make([]gbTerm, len(b))
		negQ := new(big.Rat).Neg(qCoeff)
		for j, tb := range b {
			exps := make([]int, numVars)
			for k := 0; k < numVars; k++ {
				exps[k] = qExps[k] + tb.exps[k]
			}
			out[j] = gbTerm{
				exps:  exps,
				deg:   qDeg + tb.deg,
				coeff: new(big.Rat).Mul(negQ, tb.coeff),
			}
		}
		return out
	}

	out := make([]gbTerm, 0, len(a)+len(b))
	shifted := make([]int, numVars)
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		tb := b[j]
		for k := 0; k < numVars; k++ {
			shifted[k] = qExps[k] + tb.exps[k]
		}
		sDeg := qDeg + tb.deg
		cmp := cmpMonom(a[i].exps, a[i].deg, shifted, sDeg, order)
		switch {
		case cmp > 0:
			out = append(out, a[i])
			i++
		case cmp < 0:
			exps := make([]int, numVars)
			copy(exps, shifted)
			prod := new(big.Rat).Mul(qCoeff, tb.coeff)
			prod.Neg(prod)
			out = append(out, gbTerm{exps: exps, deg: sDeg, coeff: prod})
			j++
		default:
			prod := new(big.Rat).Mul(qCoeff, tb.coeff)
			diff := new(big.Rat).Sub(a[i].coeff, prod)
			if diff.Sign() != 0 {
				out = append(out, gbTerm{exps: a[i].exps, deg: a[i].deg, coeff: diff})
			}
			i++
			j++
		}
	}
	for ; i < len(a); i++ {
		out = append(out, a[i])
	}
	for ; j < len(b); j++ {
		tb := b[j]
		exps := make([]int, numVars)
		for k := 0; k < numVars; k++ {
			exps[k] = qExps[k] + tb.exps[k]
		}
		prod := new(big.Rat).Mul(qCoeff, tb.coeff)
		prod.Neg(prod)
		out = append(out, gbTerm{exps: exps, deg: qDeg + tb.deg, coeff: prod})
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func polyToGB(p *Poly, varIdx map[string]int, numVars int, order MonomialOrder) (gbPoly, error) {
	if p.IsZero() {
		return nil, nil
	}
	terms := make([]gbTerm, 0, len(p.Terms))
	for _, m := range p.Terms {
		if m.Coeff == nil || m.Coeff.Sign() == 0 {
			continue
		}
		exps := make([]int, numVars)
		deg := 0
		for i, v := range p.Vars {
			e := m.Exps[i]
			if e == 0 {
				continue
			}
			idx, ok := varIdx[v]
			if !ok {
				return nil, fmt.Errorf("sym: variable %q not in variable list", v)
			}
			exps[idx] = e
			deg += e
		}
		terms = append(terms, gbTerm{
			exps:  exps,
			deg:   deg,
			coeff: cloneRat(m.Coeff),
		})
	}
	if len(terms) == 0 {
		return nil, nil
	}
	sort.Slice(terms, func(i, j int) bool {
		return cmpMonom(terms[i].exps, terms[i].deg, terms[j].exps, terms[j].deg, order) > 0
	})
	return terms, nil
}

func gbToExpr(p gbPoly, vars []string) Expr {
	if len(p) == 0 {
		return ConstInt(0)
	}
	terms := make([]Expr, 0, len(p))
	for _, t := range p {
		factors := make([]Expr, 0, len(vars)+1)
		factors = append(factors, ConstRat(t.coeff))
		for i, e := range t.exps {
			if e > 0 {
				factors = append(factors, PowInt(Var(vars[i]), e))
			}
		}
		terms = append(terms, Mul(factors...))
	}
	return Add(terms...)
}

func monomDivides(divisor, dividend []int) bool {
	for i := range divisor {
		if divisor[i] > dividend[i] {
			return false
		}
	}
	return true
}

func monomCoprime(a, b []int) bool {
	for i := range a {
		if a[i] > 0 && b[i] > 0 {
			return false
		}
	}
	return true
}

func monomLCM(a, b []int) (exps []int, deg int) {
	exps = make([]int, len(a))
	for i := range a {
		if a[i] >= b[i] {
			exps[i] = a[i]
		} else {
			exps[i] = b[i]
		}
		deg += exps[i]
	}
	return exps, deg
}

func monomDiff(a, b []int) (exps []int, deg int) {
	exps = make([]int, len(a))
	for i := range a {
		exps[i] = a[i] - b[i]
		deg += exps[i]
	}
	return exps, deg
}

func cloneCofRow(row []gbPoly) []gbPoly {
	out := make([]gbPoly, len(row))
	for i, p := range row {
		out[i] = p.clone()
	}
	return out
}

func normalizeVars(gens []*Poly, vars []string) ([]string, map[string]int, error) {
	var out []string
	idx := make(map[string]int)
	if len(vars) > 0 {
		for _, v := range vars {
			v = strings.TrimSpace(v)
			if v == "" {
				return nil, nil, errors.New("sym: empty variable name")
			}
			if _, exists := idx[v]; !exists {
				idx[v] = len(out)
				out = append(out, v)
			}
		}
		for _, g := range gens {
			if g == nil {
				continue
			}
			for _, v := range g.Vars {
				if _, exists := idx[v]; !exists {
					return nil, nil, fmt.Errorf("sym: variable %q not in variable list", v)
				}
			}
		}
		return out, idx, nil
	}
	seen := make(map[string]struct{})
	for _, g := range gens {
		if g == nil {
			continue
		}
		for _, v := range g.Vars {
			seen[v] = struct{}{}
		}
	}
	out = make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	for i, v := range out {
		idx[v] = i
	}
	return out, idx, nil
}

// --- Sugar-ordered critical pair heap ---

type critPair struct {
	i, j   int
	sugar  int
	lcm    []int
	lcmDeg int
	order  MonomialOrder
}

type pairHeap []*critPair

func (h pairHeap) Len() int { return len(h) }

func (h pairHeap) Less(a, b int) bool {
	pa, pb := h[a], h[b]
	if pa.sugar != pb.sugar {
		return pa.sugar < pb.sugar
	}
	if c := cmpMonom(pa.lcm, pa.lcmDeg, pb.lcm, pb.lcmDeg, pa.order); c != 0 {
		return c < 0
	}
	if pa.i != pb.i {
		return pa.i < pb.i
	}
	return pa.j < pb.j
}

func (h pairHeap) Swap(a, b int) { h[a], h[b] = h[b], h[a] }

func (h *pairHeap) Push(x any) { *h = append(*h, x.(*critPair)) }

func (h *pairHeap) Pop() any {
	old := *h
	n := len(old)
	item := old[n-1]
	old[n-1] = nil
	*h = old[:n-1]
	return item
}

type pairKey struct {
	i, j int
}

func makePairKey(a, b int) pairKey {
	if a < b {
		return pairKey{a, b}
	}
	return pairKey{b, a}
}

// hasChainDivisor checks Buchberger's chain (second) criterion:
// whether there exists k != i, j such that LM(basis[k]) divides lcm(LM_i, LM_j)
// and both pairs (i, k) and (j, k) have already been processed or safely skipped.
func hasChainDivisor(basis []gbPoly, processed map[pairKey]bool, i, j int, lcmExps []int) bool {
	for k := range basis {
		if k == i || k == j {
			continue
		}
		if !monomDivides(basis[k][0].exps, lcmExps) {
			continue
		}
		if processed[makePairKey(i, k)] && processed[makePairKey(j, k)] {
			return true
		}
	}
	return false
}

// reduceWithCofactors divides h by basis (picking the shortest matching reducer
// at each step) while maintaining the invariant:
//
//	h_out - Σ cofOut[m]*f_m == h_in - Σ cofIn[m]*f_m
//
// If sugars != nil, it updates and returns the GMNRT sugar degree.
// If skipIdx >= 0, basis[skipIdx] is excluded from division (for tail reduction).
// If tailOnly is true, only non-leading terms are reduced (leaving h[0] intact).
func reduceWithCofactors(
	h gbPoly,
	cof []gbPoly,
	sugar int,
	basis []gbPoly,
	cofRows [][]gbPoly,
	sugars []int,
	order MonomialOrder,
	skipIdx int,
	tailOnly bool,
	maxDeg int,
) (gbPoly, []gbPoly, int, error) {
	if len(h) == 0 {
		return nil, cof, sugar, nil
	}
	numVars := len(h[0].exps)
	qExps := make([]int, numVars)

	startIdx := 0
	if tailOnly {
		startIdx = 1
	}

	for !h.isZero() {
		foundTerm := -1
		bestReducer := -1
		for ti := startIdx; ti < len(h); ti++ {
			tExps := h[ti].exps
			bestLen := 0
			for k, gk := range basis {
				if k == skipIdx || len(gk) == 0 {
					continue
				}
				if monomDivides(gk[0].exps, tExps) {
					if bestReducer < 0 || len(gk) < bestLen {
						bestReducer = k
						bestLen = len(gk)
					}
				}
			}
			if bestReducer >= 0 {
				foundTerm = ti
				break
			}
		}
		if bestReducer < 0 {
			break
		}

		gk := basis[bestReducer]
		t := h[foundTerm]
		qDeg := 0
		for d := 0; d < numVars; d++ {
			qExps[d] = t.exps[d] - gk[0].exps[d]
			qDeg += qExps[d]
		}
		qCoeff := new(big.Rat).Quo(t.coeff, gk[0].coeff)

		h = gbSubMulTerm(h, qExps, qDeg, qCoeff, gk, order)
		if h.totalDegree() > maxDeg {
			return nil, nil, 0, fmt.Errorf("sym: grobner exceeded max degree (%d)", maxDeg)
		}
		if sugars != nil && bestReducer < len(sugars) {
			if s := sugars[bestReducer] + qDeg; s > sugar {
				sugar = s
			}
		}
		if cof != nil && cofRows != nil {
			gCof := cofRows[bestReducer]
			for m := range cof {
				if len(gCof[m]) == 0 {
					continue
				}
				cof[m] = gbSubMulTerm(cof[m], qExps, qDeg, qCoeff, gCof[m], order)
			}
		}
	}

	return h, cof, sugar, nil
}

// ComputeGrobner computes the monic reduced Gröbner basis of the ideal generated
// by gens over Q using Buchberger's algorithm with sugar pair selection, the
// Product and Chain criteria, full interreduction, and exact generator-space
// cofactor tracking.
func ComputeGrobner(gens []Expr, vars []string, opts GrobnerOptions) (*GrobnerBasis, error) {
	opts, err := opts.normalize()
	if err != nil {
		return nil, err
	}

	origGens := make([]Expr, len(gens))
	polys := make([]*Poly, len(gens))
	for i, e := range gens {
		if e == nil {
			return nil, fmt.Errorf("sym: generator %d is nil", i)
		}
		p, err := FromExpr(e)
		if err != nil {
			return nil, fmt.Errorf("sym: generator %d: %w", i, err)
		}
		origGens[i] = e
		polys[i] = p
	}

	varList, varIdx, err := normalizeVars(polys, vars)
	if err != nil {
		return nil, err
	}
	numVars := len(varList)
	numOrig := len(gens)

	result := &GrobnerBasis{
		Order: opts.Order,
		Vars:  varList,
		Gens:  origGens,
	}

	var basis []gbPoly
	var cofRows [][]gbPoly
	var sugars []int

	for j, p := range polys {
		if p.IsZero() {
			continue
		}
		gp, err := polyToGB(p, varIdx, numVars, opts.Order)
		if err != nil {
			return nil, err
		}
		if len(gp) == 0 {
			continue
		}
		deg := gp.totalDegree()
		if deg > opts.MaxDegree {
			return nil, fmt.Errorf("sym: grobner exceeded max degree (%d)", opts.MaxDegree)
		}

		// Scale generator to monic and seed its cofactor row.
		invLC := new(big.Rat).Inv(gp[0].coeff)
		gp = gbScale(gp, invLC)
		cof := make([]gbPoly, numOrig)
		cof[j] = gbConst(invLC, numVars)

		// Short-circuit immediately if any generator is a nonzero constant (1 ∈ I).
		if gp.isConst() {
			result.basisPoly = []gbPoly{gp}
			result.cofPoly = [][]gbPoly{cof}
			result.Basis = []Expr{gbToExpr(gp, varList)}
			result.Cofactors = [][]Expr{cofRowToExpr(cof, varList)}
			return result, nil
		}

		basis = append(basis, gp)
		cofRows = append(cofRows, cof)
		sugars = append(sugars, deg)
	}

	if len(basis) == 0 {
		return result, nil
	}

	// Build initial critical pair heap (applying Buchberger's Product criterion).
	pq := &pairHeap{}
	heap.Init(pq)
	processed := make(map[pairKey]bool)
	totalPairs := 0

	enqueuePairs := func(newIdx int) error {
		gn := basis[newIdx]
		for i := 0; i < newIdx; i++ {
			gi := basis[i]
			if monomCoprime(gi[0].exps, gn[0].exps) {
				processed[makePairKey(i, newIdx)] = true
				continue
			}
			totalPairs++
			if totalPairs > opts.MaxPairs {
				return fmt.Errorf("sym: grobner exceeded max pairs (%d)", opts.MaxPairs)
			}
			lcmExps, lcmDeg := monomLCM(gi[0].exps, gn[0].exps)
			s1 := sugars[i] + (lcmDeg - gi[0].deg)
			s2 := sugars[newIdx] + (lcmDeg - gn[0].deg)
			sugar := s1
			if s2 > sugar {
				sugar = s2
			}
			heap.Push(pq, &critPair{
				i:      i,
				j:      newIdx,
				sugar:  sugar,
				lcm:    lcmExps,
				lcmDeg: lcmDeg,
				order:  opts.Order,
			})
		}
		return nil
	}

	for m := 1; m < len(basis); m++ {
		if err := enqueuePairs(m); err != nil {
			return nil, err
		}
	}

	// Main Buchberger loop (append-only basis preserves chain-criterion soundness).
	iters := 0
	for pq.Len() > 0 {
		pair := heap.Pop(pq).(*critPair)
		pk := makePairKey(pair.i, pair.j)
		if processed[pk] {
			continue
		}
		if hasChainDivisor(basis, processed, pair.i, pair.j, pair.lcm) {
			processed[pk] = true
			continue
		}

		iters++
		if iters > opts.MaxIters {
			return nil, fmt.Errorf("sym: grobner exceeded max iterations (%d)", opts.MaxIters)
		}
		if pair.lcmDeg > opts.MaxDegree {
			return nil, fmt.Errorf("sym: grobner exceeded max degree (%d)", opts.MaxDegree)
		}

		gi, gj := basis[pair.i], basis[pair.j]
		uiExps, uiDeg := monomDiff(pair.lcm, gi[0].exps)
		ujExps, ujDeg := monomDiff(pair.lcm, gj[0].exps)
		invCi := new(big.Rat).Inv(gi[0].coeff)
		invCj := new(big.Rat).Inv(gj[0].coeff)
		negInvCi := new(big.Rat).Neg(invCi)

		// S = (lcm/LT_i)*g_i - (lcm/LT_j)*g_j
		sPoly := gbSubMulTerm(nil, uiExps, uiDeg, negInvCi, gi, opts.Order)
		sPoly = gbSubMulTerm(sPoly, ujExps, ujDeg, invCj, gj, opts.Order)

		sCof := make([]gbPoly, numOrig)
		ciRow, cjRow := cofRows[pair.i], cofRows[pair.j]
		for m := 0; m < numOrig; m++ {
			var cm gbPoly
			if len(ciRow[m]) > 0 {
				cm = gbSubMulTerm(cm, uiExps, uiDeg, negInvCi, ciRow[m], opts.Order)
			}
			if len(cjRow[m]) > 0 {
				cm = gbSubMulTerm(cm, ujExps, ujDeg, invCj, cjRow[m], opts.Order)
			}
			sCof[m] = cm
		}

		rem, remCof, remSugar, err := reduceWithCofactors(
			sPoly, sCof, pair.sugar, basis, cofRows, sugars, opts.Order, -1, false, opts.MaxDegree,
		)
		if err != nil {
			return nil, err
		}
		processed[pk] = true

		if rem.isZero() {
			continue
		}

		// Normalize new basis element to monic and scale its cofactor row identically.
		invLC := new(big.Rat).Inv(rem[0].coeff)
		rem = gbScale(rem, invLC)
		for m := range remCof {
			if len(remCof[m]) > 0 {
				remCof[m] = gbScale(remCof[m], invLC)
			}
		}

		if rem.isConst() {
			result.basisPoly = []gbPoly{rem}
			result.cofPoly = [][]gbPoly{remCof}
			result.Basis = []Expr{gbToExpr(rem, varList)}
			result.Cofactors = [][]Expr{cofRowToExpr(remCof, varList)}
			return result, nil
		}

		newIdx := len(basis)
		basis = append(basis, rem)
		cofRows = append(cofRows, remCof)
		sugars = append(sugars, remSugar)
		if err := enqueuePairs(newIdx); err != nil {
			return nil, err
		}
	}

	// Step 1 of interreduction: minimize basis by dropping elements whose LM is
	// divisible by another element's LM (keep the first occurrence on ties).
	var minBasis []gbPoly
	var minCofs [][]gbPoly
	for i, gi := range basis {
		redundant := false
		for j, gj := range basis {
			if i == j {
				continue
			}
			if monomDivides(gj[0].exps, gi[0].exps) {
				if j < i || !monomDivides(gi[0].exps, gj[0].exps) {
					redundant = true
					break
				}
			}
		}
		if !redundant {
			minBasis = append(minBasis, gi.clone())
			minCofs = append(minCofs, cloneCofRow(cofRows[i]))
		}
	}

	// Sort minimal basis by ascending LM so tail reduction can proceed in one clean pass.
	perm := make([]int, len(minBasis))
	for i := range perm {
		perm[i] = i
	}
	sort.Slice(perm, func(a, b int) bool {
		pa, pb := minBasis[perm[a]][0], minBasis[perm[b]][0]
		return cmpMonom(pa.exps, pa.deg, pb.exps, pb.deg, opts.Order) < 0
	})
	orderedBasis := make([]gbPoly, len(minBasis))
	orderedCofs := make([][]gbPoly, len(minBasis))
	for i, p := range perm {
		orderedBasis[i] = minBasis[p]
		orderedCofs[i] = minCofs[p]
	}

	// Step 2 of interreduction: full tail reduction (monic reduced Gröbner basis).
	for i := range orderedBasis {
		red, redCof, _, err := reduceWithCofactors(
			orderedBasis[i], orderedCofs[i], 0, orderedBasis, orderedCofs, nil, opts.Order, i, true, opts.MaxDegree,
		)
		if err != nil {
			return nil, err
		}
		invLC := new(big.Rat).Inv(red[0].coeff)
		red = gbScale(red, invLC)
		for m := range redCof {
			if len(redCof[m]) > 0 {
				redCof[m] = gbScale(redCof[m], invLC)
			}
		}
		orderedBasis[i] = red
		orderedCofs[i] = redCof
	}

	// Present final reduced basis in descending LM order.
	for i, j := 0, len(orderedBasis)-1; i < j; i, j = i+1, j-1 {
		orderedBasis[i], orderedBasis[j] = orderedBasis[j], orderedBasis[i]
		orderedCofs[i], orderedCofs[j] = orderedCofs[j], orderedCofs[i]
	}

	result.basisPoly = orderedBasis
	result.cofPoly = orderedCofs
	result.Basis = make([]Expr, len(orderedBasis))
	result.Cofactors = make([][]Expr, len(orderedBasis))
	for i := range orderedBasis {
		result.Basis[i] = gbToExpr(orderedBasis[i], varList)
		result.Cofactors[i] = cofRowToExpr(orderedCofs[i], varList)
	}
	return result, nil
}

func cofRowToExpr(row []gbPoly, vars []string) []Expr {
	out := make([]Expr, len(row))
	for i, p := range row {
		out[i] = gbToExpr(p, vars)
	}
	return out
}

func liftGBPoly(p gbPoly, oldVars, newVars int) gbPoly {
	if len(p) == 0 || oldVars == newVars {
		return p
	}
	out := make([]gbTerm, len(p))
	for i, t := range p {
		exps := make([]int, newVars)
		copy(exps, t.exps)
		out[i] = gbTerm{
			exps:  exps,
			deg:   t.deg,
			coeff: cloneRat(t.coeff),
		}
	}
	return out
}

// IdealMember decides whether target ∈ ⟨gb.Gens⟩ via multivariate division by the
// reduced Gröbner basis. When member is true, it emits exact cofactors satisfying
// target == Σ cofactors[j] * gb.Gens[j] and remainder == 0. When member is false,
// cofactors is nil and remainder is the unique nonzero canonical normal form.
func IdealMember(gb *GrobnerBasis, target Expr) (member bool, cofactors []Expr, remainder Expr, err error) {
	if gb == nil {
		return false, nil, nil, errors.New("sym: nil GrobnerBasis")
	}
	if target == nil {
		return false, nil, nil, errors.New("sym: nil target expression")
	}
	tp, err := FromExpr(target)
	if err != nil {
		return false, nil, nil, fmt.Errorf("sym: target: %w", err)
	}

	// Build variable index from gb.Vars; append any extra variables appearing only
	// in target so membership tests like y*(x^2-1) ∈ ⟨x^2-1⟩ remain sound under
	// lex, grlex, and grevlex (trailing zero exponents do not alter LM comparisons).
	vars := make([]string, len(gb.Vars))
	copy(vars, gb.Vars)
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	for _, v := range tp.Vars {
		if _, ok := varIdx[v]; !ok {
			varIdx[v] = len(vars)
			vars = append(vars, v)
		}
	}

	tgb, err := polyToGB(tp, varIdx, len(vars), gb.Order)
	if err != nil {
		return false, nil, nil, err
	}
	if tgb.isZero() {
		zeros := make([]Expr, len(gb.Gens))
		for i := range zeros {
			zeros[i] = ConstInt(0)
		}
		return true, zeros, ConstInt(0), nil
	}
	if len(gb.basisPoly) == 0 {
		return false, nil, gbToExpr(tgb, vars), nil
	}

	basis := gb.basisPoly
	cofRows := gb.cofPoly
	if len(vars) != len(gb.Vars) {
		basis = make([]gbPoly, len(gb.basisPoly))
		cofRows = make([][]gbPoly, len(gb.cofPoly))
		for i := range gb.basisPoly {
			basis[i] = liftGBPoly(gb.basisPoly[i], len(gb.Vars), len(vars))
			row := make([]gbPoly, len(gb.cofPoly[i]))
			for j := range gb.cofPoly[i] {
				row[j] = liftGBPoly(gb.cofPoly[i][j], len(gb.Vars), len(vars))
			}
			cofRows[i] = row
		}
	}

	// reduceWithCofactors maintains: rem - Σ cof[j]*f_j == tgb.
	// Thus when rem == 0, tgb == Σ (-cof[j])*f_j.
	cof := make([]gbPoly, len(gb.Gens))
	rem, cof, _, err := reduceWithCofactors(
		tgb, cof, 0, basis, cofRows, nil, gb.Order, -1, false, maxIntVal,
	)
	if err != nil {
		return false, nil, nil, err
	}
	if rem.isZero() {
		outCof := make([]Expr, len(cof))
		for j, p := range cof {
			outCof[j] = gbToExpr(gbNeg(p), vars)
		}
		return true, outCof, ConstInt(0), nil
	}
	return false, nil, gbToExpr(rem, vars), nil
}

const maxIntVal = int(^uint(0) >> 1)

// Nullstellensatz checks whether 1 ∈ ⟨gens⟩ (no common zero over C). When
// inconsistent is true, cofactors satisfy 1 == Σ cofactors[j] * gens[j].
// To prove a polynomial g vanishes on V(f1..fm) via the Rabinowitsch trick,
// include 1 - t*g in gens with a fresh variable t.
func Nullstellensatz(gens []Expr, vars []string, opts GrobnerOptions) (inconsistent bool, cofactors []Expr, err error) {
	gb, err := ComputeGrobner(gens, vars, opts)
	if err != nil {
		return false, nil, err
	}
	if len(gb.basisPoly) == 1 && gb.basisPoly[0].isConst() {
		invC := new(big.Rat).Inv(gb.basisPoly[0][0].coeff)
		cof := make([]Expr, len(gb.cofPoly[0]))
		for j, p := range gb.cofPoly[0] {
			cof[j] = gbToExpr(gbScale(p, invC), gb.Vars)
		}
		return true, cof, nil
	}
	return false, nil, nil
}

// VerifyCofactors independently verifies target == Σ cofactors[j] * gens[j]
// using exact canonical polynomial arithmetic over Q (sym.Poly).
func VerifyCofactors(gens []Expr, target Expr, cofactors []Expr) (bool, error) {
	if len(cofactors) != len(gens) {
		return false, fmt.Errorf("sym: cofactor count %d does not match generator count %d", len(cofactors), len(gens))
	}
	tp, err := FromExpr(target)
	if err != nil {
		return false, fmt.Errorf("sym: target: %w", err)
	}
	sum := ZeroPoly()
	for j := range gens {
		gp, err := FromExpr(gens[j])
		if err != nil {
			return false, fmt.Errorf("sym: generator %d: %w", j, err)
		}
		cp, err := FromExpr(cofactors[j])
		if err != nil {
			return false, fmt.Errorf("sym: cofactor %d: %w", j, err)
		}
		sum = sum.Add(cp.Mul(gp))
	}
	return tp.Equal(sum), nil
}

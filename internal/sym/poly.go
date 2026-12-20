package sym

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Monomial stores a non-zero rational coefficient and non-negative variable
// exponents parallel to Poly.Vars.
type Monomial struct {
	Exps  []int
	Coeff *big.Rat
}

// Poly is a canonical sparse multivariate polynomial over Q.
//
// Invariants:
//   - Vars is sorted ascending and deduplicated.
//   - Every Monomial in Terms has len(Exps) == len(Vars), all Exps >= 0,
//     and non-nil non-zero Coeff.
//   - Terms is strictly sorted in descending lexicographic exponent order.
//   - IsZero() iff p == nil || len(p.Terms) == 0.
type Poly struct {
	Vars  []string
	Terms []Monomial
}

const maxPolyPow = 1000

// ZeroPoly returns the zero polynomial.
func ZeroPoly() *Poly {
	return &Poly{}
}

// ConstPoly returns a constant polynomial r.
func ConstPoly(r *big.Rat) *Poly {
	if r == nil || r.Sign() == 0 {
		return ZeroPoly()
	}
	return &Poly{
		Terms: []Monomial{{Exps: nil, Coeff: cloneRat(r)}},
	}
}

// VarPoly returns the single-variable polynomial x.
func VarPoly(name string) *Poly {
	return &Poly{
		Vars:  []string{name},
		Terms: []Monomial{{Exps: []int{1}, Coeff: big.NewRat(1, 1)}},
	}
}

// IsZero reports whether p is identically zero.
func (p *Poly) IsZero() bool {
	return p == nil || len(p.Terms) == 0
}

// IsConst returns the constant value and true if p has degree <= 0.
func (p *Poly) IsConst() (*big.Rat, bool) {
	if p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if len(p.Terms) != 1 {
		return nil, false
	}
	for _, e := range p.Terms[0].Exps {
		if e != 0 {
			return nil, false
		}
	}
	return cloneRat(p.Terms[0].Coeff), true
}

// Degree returns the total degree of p (-1 for the zero polynomial).
func (p *Poly) Degree() int {
	if p.IsZero() {
		return -1
	}
	best := 0
	for _, t := range p.Terms {
		d := 0
		for _, e := range t.Exps {
			d += e
		}
		if d > best {
			best = d
		}
	}
	return best
}

// Clone returns a deep copy of p.
func (p *Poly) Clone() *Poly {
	if p.IsZero() {
		return ZeroPoly()
	}
	vars := make([]string, len(p.Vars))
	copy(vars, p.Vars)
	terms := make([]Monomial, len(p.Terms))
	for i, t := range p.Terms {
		exps := make([]int, len(t.Exps))
		copy(exps, t.Exps)
		terms[i] = Monomial{Exps: exps, Coeff: cloneRat(t.Coeff)}
	}
	return &Poly{Vars: vars, Terms: terms}
}

// cmpExps compares exponent vectors in descending lexicographic order.
// Returns < 0 if a should come BEFORE b.
func cmpExps(a, b []int) int {
	for i := 0; i < len(a); i++ {
		if a[i] != b[i] {
			if a[i] > b[i] {
				return -1
			}
			return 1
		}
	}
	return 0
}

func expsKey(exps []int) string {
	if len(exps) == 0 {
		return ""
	}
	var sb strings.Builder
	for i, e := range exps {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(fmt.Sprintf("%d", e))
	}
	return sb.String()
}

// canonicalizePoly normalizes variable ordering (dropping unused variables),
// merges duplicate monomials, removes zeros, and sorts terms descending lex.
func canonicalizePoly(vars []string, terms []Monomial) *Poly {
	if len(terms) == 0 {
		return ZeroPoly()
	}
	merged := make(map[string]Monomial, len(terms))
	for _, t := range terms {
		if t.Coeff == nil || t.Coeff.Sign() == 0 {
			continue
		}
		key := expsKey(t.Exps)
		if existing, ok := merged[key]; ok {
			existing.Coeff.Add(existing.Coeff, t.Coeff)
			if existing.Coeff.Sign() == 0 {
				delete(merged, key)
			} else {
				merged[key] = existing
			}
		} else {
			exps := make([]int, len(vars))
			copy(exps, t.Exps)
			merged[key] = Monomial{Exps: exps, Coeff: cloneRat(t.Coeff)}
		}
	}
	if len(merged) == 0 {
		return ZeroPoly()
	}

	// Find which variables actually appear with non-zero exponent.
	used := make([]bool, len(vars))
	outTerms := make([]Monomial, 0, len(merged))
	for _, m := range merged {
		for i, e := range m.Exps {
			if e != 0 {
				used[i] = true
			}
		}
		outTerms = append(outTerms, m)
	}

	var keptVars []string
	var keepIdx []int
	for i, v := range vars {
		if used[i] {
			keptVars = append(keptVars, v)
			keepIdx = append(keepIdx, i)
		}
	}
	if len(keepIdx) != len(vars) {
		for i := range outTerms {
			ne := make([]int, len(keepIdx))
			for j, idx := range keepIdx {
				ne[j] = outTerms[i].Exps[idx]
			}
			outTerms[i].Exps = ne
		}
	}

	sort.Slice(outTerms, func(i, j int) bool {
		return cmpExps(outTerms[i].Exps, outTerms[j].Exps) < 0
	})
	return &Poly{Vars: keptVars, Terms: outTerms}
}

func alignVars(a, b *Poly) (vars []string, idxA, idxB []int) {
	va := []string(nil)
	vb := []string(nil)
	if a != nil {
		va = a.Vars
	}
	if b != nil {
		vb = b.Vars
	}
	i, j := 0, 0
	for i < len(va) && j < len(vb) {
		switch {
		case va[i] < vb[j]:
			vars = append(vars, va[i])
			idxA = append(idxA, i)
			idxB = append(idxB, -1)
			i++
		case va[i] > vb[j]:
			vars = append(vars, vb[j])
			idxA = append(idxA, -1)
			idxB = append(idxB, j)
			j++
		default:
			vars = append(vars, va[i])
			idxA = append(idxA, i)
			idxB = append(idxB, j)
			i++
			j++
		}
	}
	for ; i < len(va); i++ {
		vars = append(vars, va[i])
		idxA = append(idxA, i)
		idxB = append(idxB, -1)
	}
	for ; j < len(vb); j++ {
		vars = append(vars, vb[j])
		idxA = append(idxA, -1)
		idxB = append(idxB, j)
	}
	return vars, idxA, idxB
}

func liftExps(src []int, mapping []int) []int {
	if len(mapping) == 0 {
		return nil
	}
	dst := make([]int, len(mapping))
	for i, srcIdx := range mapping {
		if srcIdx >= 0 {
			dst[i] = src[srcIdx]
		}
	}
	return dst
}

// Neg returns -p.
func (p *Poly) Neg() *Poly {
	if p.IsZero() {
		return ZeroPoly()
	}
	return p.Scale(ratNeg1)
}

// Scale returns c * p.
func (p *Poly) Scale(c *big.Rat) *Poly {
	if p.IsZero() || c == nil || c.Sign() == 0 {
		return ZeroPoly()
	}
	vars := make([]string, len(p.Vars))
	copy(vars, p.Vars)
	terms := make([]Monomial, len(p.Terms))
	for i, t := range p.Terms {
		exps := make([]int, len(t.Exps))
		copy(exps, t.Exps)
		terms[i] = Monomial{Exps: exps, Coeff: new(big.Rat).Mul(t.Coeff, c)}
	}
	return &Poly{Vars: vars, Terms: terms}
}

// Add returns p + q.
func (p *Poly) Add(q *Poly) *Poly {
	if p.IsZero() {
		return q.Clone()
	}
	if q.IsZero() {
		return p.Clone()
	}
	vars, idxA, idxB := alignVars(p, q)
	terms := make([]Monomial, 0, len(p.Terms)+len(q.Terms))
	for _, t := range p.Terms {
		terms = append(terms, Monomial{Exps: liftExps(t.Exps, idxA), Coeff: cloneRat(t.Coeff)})
	}
	for _, t := range q.Terms {
		terms = append(terms, Monomial{Exps: liftExps(t.Exps, idxB), Coeff: cloneRat(t.Coeff)})
	}
	return canonicalizePoly(vars, terms)
}

// Sub returns p - q.
func (p *Poly) Sub(q *Poly) *Poly {
	if q.IsZero() {
		return p.Clone()
	}
	return p.Add(q.Neg())
}

// Mul returns p * q.
func (p *Poly) Mul(q *Poly) *Poly {
	if p.IsZero() || q.IsZero() {
		return ZeroPoly()
	}
	vars, idxA, idxB := alignVars(p, q)
	terms := make([]Monomial, 0, len(p.Terms)*len(q.Terms))
	for _, ta := range p.Terms {
		ea := liftExps(ta.Exps, idxA)
		for _, tb := range q.Terms {
			eb := liftExps(tb.Exps, idxB)
			var exps []int
			if len(vars) > 0 {
				exps = make([]int, len(vars))
				for k := range vars {
					exps[k] = ea[k] + eb[k]
				}
			}
			terms = append(terms, Monomial{
				Exps:  exps,
				Coeff: new(big.Rat).Mul(ta.Coeff, tb.Coeff),
			})
		}
	}
	return canonicalizePoly(vars, terms)
}

// Pow returns p^n for non-negative integer n.
func (p *Poly) Pow(n int) (*Poly, error) {
	if n < 0 {
		return nil, fmt.Errorf("sym: negative polynomial exponent %d", n)
	}
	if n > maxPolyPow {
		return nil, fmt.Errorf("sym: polynomial exponent %d exceeds limit %d", n, maxPolyPow)
	}
	res := ConstPoly(ratOne)
	base := p.Clone()
	for n > 0 {
		if n&1 == 1 {
			res = res.Mul(base)
		}
		n >>= 1
		if n > 0 {
			base = base.Mul(base)
		}
	}
	return res, nil
}

// Equal reports exact equality of polynomials p and q.
func (p *Poly) Equal(q *Poly) bool {
	return p.Sub(q).IsZero()
}

// Eval evaluates p exactly over Q at env (missing variables default to 0).
func (p *Poly) Eval(env map[string]*big.Rat) *big.Rat {
	sum := new(big.Rat)
	if p.IsZero() {
		return sum
	}
	vals := make([]*big.Rat, len(p.Vars))
	for i, v := range p.Vars {
		if r, ok := env[v]; ok && r != nil {
			vals[i] = r
		} else {
			vals[i] = ratZero
		}
	}
	for _, t := range p.Terms {
		term := cloneRat(t.Coeff)
		zero := false
		for i, e := range t.Exps {
			if e == 0 {
				continue
			}
			if vals[i].Sign() == 0 {
				zero = true
				break
			}
			pw, err := ratPowInt(vals[i], int64(e))
			if err != nil {
				continue
			}
			term.Mul(term, pw)
		}
		if !zero {
			sum.Add(sum, term)
		}
	}
	return sum
}

// ToExpr converts p back to a canonical Expr.
func (p *Poly) ToExpr() Expr {
	if p.IsZero() {
		return ConstInt(0)
	}
	terms := make([]Expr, 0, len(p.Terms))
	for _, t := range p.Terms {
		factors := make([]Expr, 0, len(p.Vars)+1)
		factors = append(factors, ConstRat(t.Coeff))
		for i, e := range t.Exps {
			if e == 0 {
				continue
			}
			factors = append(factors, PowInt(Var(p.Vars[i]), e))
		}
		terms = append(terms, Mul(factors...))
	}
	return Add(terms...)
}

// String formats p canonically.
func (p *Poly) String() string {
	return p.ToExpr().String()
}

// FromExpr converts a polynomial Expr over Q into canonical *Poly form.
func FromExpr(e Expr) (*Poly, error) {
	if e == nil {
		return nil, errors.New("sym: nil expression")
	}
	switch x := e.(type) {
	case *ConstExpr:
		return ConstPoly(x.Val), nil
	case *VarExpr:
		return VarPoly(x.Name), nil
	case *AddExpr:
		acc := ZeroPoly()
		for _, t := range x.Terms {
			tp, err := FromExpr(t)
			if err != nil {
				return nil, err
			}
			acc = acc.Add(tp)
		}
		return acc, nil
	case *MulExpr:
		acc := ConstPoly(ratOne)
		for _, f := range x.Factors {
			fp, err := FromExpr(f)
			if err != nil {
				return nil, err
			}
			acc = acc.Mul(fp)
		}
		return acc, nil
	case *PowExpr:
		ec, ok := x.Exp.(*ConstExpr)
		if !ok {
			return nil, fmt.Errorf("sym: non-constant exponent %s in polynomial", x.Exp.String())
		}
		n, ok := isRatInt(ec.Val)
		if !ok || n < 0 {
			return nil, fmt.Errorf("sym: invalid polynomial exponent %s", ec.Val.RatString())
		}
		bp, err := FromExpr(x.Base)
		if err != nil {
			return nil, err
		}
		return bp.Pow(int(n))
	case *CallExpr:
		return nil, fmt.Errorf("sym: function call %s is not polynomial", x.String())
	default:
		return nil, fmt.Errorf("sym: unknown expr node %T", e)
	}
}

// polyDivExact divides num by den assuming exact divisibility over Q[Vars].
// Used by Bareiss fraction-free elimination (NOT general multivariate GCD).
func polyDivExact(num, den *Poly) (*Poly, error) {
	if den.IsZero() {
		return nil, errors.New("sym: exact polynomial division by zero")
	}
	if num.IsZero() {
		return ZeroPoly(), nil
	}
	if c, ok := den.IsConst(); ok {
		return num.Scale(new(big.Rat).Inv(c)), nil
	}
	vars, idxN, idxD := alignVars(num, den)
	lift := func(p *Poly, idx []int) *Poly {
		terms := make([]Monomial, len(p.Terms))
		for i, t := range p.Terms {
			terms[i] = Monomial{Exps: liftExps(t.Exps, idx), Coeff: cloneRat(t.Coeff)}
		}
		sort.Slice(terms, func(i, j int) bool {
			return cmpExps(terms[i].Exps, terms[j].Exps) < 0
		})
		return &Poly{Vars: vars, Terms: terms}
	}
	rem := lift(num, idxN)
	d := lift(den, idxD)
	dLT := d.Terms[0]
	var qTerms []Monomial

	const maxSteps = 50000
	for step := 0; !rem.IsZero(); step++ {
		if step > maxSteps {
			return nil, errors.New("sym: exact polynomial division exceeded step limit")
		}
		rLT := rem.Terms[0]
		qExps := make([]int, len(vars))
		for i := range vars {
			diff := rLT.Exps[i] - dLT.Exps[i]
			if diff < 0 {
				return nil, fmt.Errorf("sym: %s is not exactly divisible by %s", num.String(), den.String())
			}
			qExps[i] = diff
		}
		qCoeff := new(big.Rat).Quo(rLT.Coeff, dLT.Coeff)
		qt := Monomial{Exps: qExps, Coeff: qCoeff}
		qTerms = append(qTerms, qt)

		// Compute qt * d and subtract from rem in aligned variable space.
		subTerms := make([]Monomial, 0, len(rem.Terms)+len(d.Terms))
		for _, rt := range rem.Terms {
			subTerms = append(subTerms, Monomial{Exps: append([]int(nil), rt.Exps...), Coeff: cloneRat(rt.Coeff)})
		}
		for _, dt := range d.Terms {
			exps := make([]int, len(vars))
			for i := range vars {
				exps[i] = dt.Exps[i] + qExps[i]
			}
			subTerms = append(subTerms, Monomial{
				Exps:  exps,
				Coeff: new(big.Rat).Neg(new(big.Rat).Mul(qCoeff, dt.Coeff)),
			})
		}
		remMerged := make(map[string]Monomial, len(subTerms))
		for _, m := range subTerms {
			k := expsKey(m.Exps)
			if ex, ok := remMerged[k]; ok {
				ex.Coeff.Add(ex.Coeff, m.Coeff)
				if ex.Coeff.Sign() == 0 {
					delete(remMerged, k)
				} else {
					remMerged[k] = ex
				}
			} else if m.Coeff.Sign() != 0 {
				remMerged[k] = m
			}
		}
		newTerms := make([]Monomial, 0, len(remMerged))
		for _, m := range remMerged {
			newTerms = append(newTerms, m)
		}
		sort.Slice(newTerms, func(i, j int) bool {
			return cmpExps(newTerms[i].Exps, newTerms[j].Exps) < 0
		})
		rem = &Poly{Vars: vars, Terms: newTerms}
	}
	return canonicalizePoly(vars, qTerms), nil
}

// --- Rational Functions (Frac) ---

// Frac represents a rational function Num / Den over Q[Vars].
// Equality uses cross-multiplication (no multivariate GCD in TCB).
type Frac struct {
	Num *Poly
	Den *Poly
}

// cancelCommonMonomialAndScale removes only common variable powers (monomial
// factor) and normalizes Den's leading coefficient to 1. This is O(terms) and
// does NOT perform multivariate polynomial GCD.
func cancelCommonMonomialAndScale(num, den *Poly) *Frac {
	if num.IsZero() {
		return &Frac{Num: ZeroPoly(), Den: ConstPoly(ratOne)}
	}
	if den.IsZero() {
		return &Frac{Num: num.Clone(), Den: ZeroPoly()}
	}
	vars, idxN, idxD := alignVars(num, den)
	if len(vars) > 0 {
		minExp := make([]int, len(vars))
		first := true
		update := func(terms []Monomial, idx []int) {
			for _, t := range terms {
				for k, srcIdx := range idx {
					e := 0
					if srcIdx >= 0 {
						e = t.Exps[srcIdx]
					}
					if first || e < minExp[k] {
						minExp[k] = e
					}
				}
				first = false
			}
		}
		update(num.Terms, idxN)
		update(den.Terms, idxD)

		hasCommon := false
		for _, e := range minExp {
			if e > 0 {
				hasCommon = true
				break
			}
		}
		if hasCommon {
			strip := func(p *Poly, idx []int) *Poly {
				terms := make([]Monomial, len(p.Terms))
				for i, t := range p.Terms {
					exps := make([]int, len(vars))
					for k, srcIdx := range idx {
						e := 0
						if srcIdx >= 0 {
							e = t.Exps[srcIdx]
						}
						exps[k] = e - minExp[k]
					}
					terms[i] = Monomial{Exps: exps, Coeff: cloneRat(t.Coeff)}
				}
				return canonicalizePoly(vars, terms)
			}
			num = strip(num, idxN)
			den = strip(den, idxD)
		}
	}
	// Normalize leading coefficient of den to 1.
	lc := den.Terms[0].Coeff
	if lc.Cmp(ratOne) != 0 {
		inv := new(big.Rat).Inv(lc)
		num = num.Scale(inv)
		den = den.Scale(inv)
	}
	return &Frac{Num: num, Den: den}
}

// IsZero reports whether f's numerator is identically zero.
func (f *Frac) IsZero() bool {
	return f == nil || f.Num.IsZero()
}

// String formats f as an expression string.
func (f *Frac) String() string {
	return f.ToExpr().String()
}

// ToExpr converts f to an Expr (splits sum terms over a monomial denominator
// for cleaner printing like `p_r^2/(2*m) + p_phi^2/(2*m*r^2) - k/r`).
func (f *Frac) ToExpr() Expr {
	if f == nil || f.Num.IsZero() {
		return ConstInt(0)
	}
	if f.Den == nil || f.Den.IsZero() {
		return Div(f.Num.ToExpr(), ConstInt(0))
	}
	if c, ok := f.Den.IsConst(); ok {
		return f.Num.Scale(new(big.Rat).Inv(c)).ToExpr()
	}
	// If denominator is a single monomial, split numerator terms cleanly.
	if len(f.Den.Terms) == 1 {
		dm := f.Den.Terms[0]
		invC := new(big.Rat).Inv(dm.Coeff)
		denFactors := make([]Expr, 0, len(f.Den.Vars))
		for i, e := range dm.Exps {
			if e > 0 {
				denFactors = append(denFactors, PowInt(Var(f.Den.Vars[i]), -e))
			}
		}
		denInv := Mul(denFactors...)
		terms := make([]Expr, 0, len(f.Num.Terms))
		for _, nt := range f.Num.Terms {
			np := canonicalizePoly(f.Num.Vars, []Monomial{{Exps: nt.Exps, Coeff: new(big.Rat).Mul(nt.Coeff, invC)}})
			terms = append(terms, Mul(np.ToExpr(), denInv))
		}
		return Add(terms...)
	}
	return Div(f.Num.ToExpr(), f.Den.ToExpr())
}

func fracAdd(a, b *Frac) *Frac {
	if a.IsZero() {
		return &Frac{Num: b.Num.Clone(), Den: b.Den.Clone()}
	}
	if b.IsZero() {
		return &Frac{Num: a.Num.Clone(), Den: a.Den.Clone()}
	}
	if a.Den.Equal(b.Den) {
		return cancelCommonMonomialAndScale(a.Num.Add(b.Num), a.Den.Clone())
	}
	num := a.Num.Mul(b.Den).Add(b.Num.Mul(a.Den))
	den := a.Den.Mul(b.Den)
	return cancelCommonMonomialAndScale(num, den)
}

func fracMul(a, b *Frac) *Frac {
	if a.IsZero() || b.IsZero() {
		return &Frac{Num: ZeroPoly(), Den: ConstPoly(ratOne)}
	}
	return cancelCommonMonomialAndScale(a.Num.Mul(b.Num), a.Den.Mul(b.Den))
}

func fracPowInt(a *Frac, n int) (*Frac, error) {
	if n == 0 {
		return &Frac{Num: ConstPoly(ratOne), Den: ConstPoly(ratOne)}, nil
	}
	if n < 0 {
		if a.Num.IsZero() {
			return nil, errors.New("sym: division by zero in rational power")
		}
		num, err := a.Den.Pow(-n)
		if err != nil {
			return nil, err
		}
		den, err := a.Num.Pow(-n)
		if err != nil {
			return nil, err
		}
		return cancelCommonMonomialAndScale(num, den), nil
	}
	num, err := a.Num.Pow(n)
	if err != nil {
		return nil, err
	}
	den, err := a.Den.Pow(n)
	if err != nil {
		return nil, err
	}
	return cancelCommonMonomialAndScale(num, den), nil
}

// FromExprFrac converts a rational Expr (constants, vars, +, -, *, /, integer ^) into a *Frac.
func FromExprFrac(e Expr) (*Frac, error) {
	if e == nil {
		return nil, errors.New("sym: nil expression")
	}
	switch x := e.(type) {
	case *ConstExpr:
		return &Frac{Num: ConstPoly(x.Val), Den: ConstPoly(ratOne)}, nil
	case *VarExpr:
		return &Frac{Num: VarPoly(x.Name), Den: ConstPoly(ratOne)}, nil
	case *AddExpr:
		acc := &Frac{Num: ZeroPoly(), Den: ConstPoly(ratOne)}
		for _, t := range x.Terms {
			tf, err := FromExprFrac(t)
			if err != nil {
				return nil, err
			}
			acc = fracAdd(acc, tf)
		}
		return acc, nil
	case *MulExpr:
		acc := &Frac{Num: ConstPoly(ratOne), Den: ConstPoly(ratOne)}
		for _, f := range x.Factors {
			ff, err := FromExprFrac(f)
			if err != nil {
				return nil, err
			}
			acc = fracMul(acc, ff)
		}
		return acc, nil
	case *PowExpr:
		ec, ok := x.Exp.(*ConstExpr)
		if !ok {
			return nil, fmt.Errorf("sym: non-constant exponent %s in rational expression", x.Exp.String())
		}
		n, ok := isRatInt(ec.Val)
		if !ok {
			return nil, fmt.Errorf("sym: non-integer exponent %s in rational expression", ec.Val.RatString())
		}
		if n > maxPolyPow || n < -maxPolyPow {
			return nil, fmt.Errorf("sym: exponent %d exceeds limit %d", n, maxPolyPow)
		}
		bf, err := FromExprFrac(x.Base)
		if err != nil {
			return nil, err
		}
		return fracPowInt(bf, int(n))
	case *CallExpr:
		return nil, fmt.Errorf("sym: function call %s is not rational", x.String())
	default:
		return nil, fmt.Errorf("sym: unknown expr node %T", e)
	}
}

// EqualFrac checks rational-function equality a == b via exact cross-multiplication
// p1*q2 - p2*q1 == 0 without multivariate GCD.
func EqualFrac(a, b *Frac) (bool, *Poly) {
	if a == nil || b == nil || a.Den == nil || b.Den == nil || a.Den.IsZero() || b.Den.IsZero() {
		return false, nil
	}
	diff := a.Num.Mul(b.Den).Sub(b.Num.Mul(a.Den))
	return diff.IsZero(), diff
}

// --- Exact Equality Test & Deterministic Counterexample Search ---

// PolyEq tests exact equality lhs == rhs as multivariate polynomials (or rational
// functions via cross-multiplication if negative integer exponents are present).
// When nonzero, returns a deterministic small-integer counterexample witness
// verified over Q (avoiding denominator zeros).
func PolyEq(lhs, rhs Expr) (proved bool, residual Expr, witness map[string]*big.Rat, err error) {
	diffExpr := Sub(lhs, rhs)
	if p, perr := FromExpr(diffExpr); perr == nil {
		if p.IsZero() {
			return true, ConstInt(0), nil, nil
		}
		w := findWitness(p)
		return false, p.ToExpr(), w, nil
	}

	fa, errA := FromExprFrac(lhs)
	fb, errB := FromExprFrac(rhs)
	if errA != nil || errB != nil {
		if errA != nil {
			return false, diffExpr, nil, errA
		}
		return false, diffExpr, nil, errB
	}
	eq, crossDiff := EqualFrac(fa, fb)
	if eq {
		return true, ConstInt(0), nil, nil
	}
	var resFrac *Frac
	if fa.Den.Equal(fb.Den) {
		resFrac = cancelCommonMonomialAndScale(fa.Num.Sub(fb.Num), fa.Den.Clone())
	} else {
		resFrac = cancelCommonMonomialAndScale(crossDiff, fa.Den.Mul(fb.Den))
	}
	w := findWitness(crossDiff, fa.Den, fb.Den)
	return false, resFrac.ToExpr(), w, nil
}

// SimplifyEq is an alias for PolyEq matching the canonical CAS contract.
func SimplifyEq(lhs, rhs Expr) (proved bool, residual Expr, witness map[string]*big.Rat, err error) {
	return PolyEq(lhs, rhs)
}

func findWitness(p *Poly, avoids ...*Poly) map[string]*big.Rat {
	// Collect union of variables across p and avoids.
	seen := make(map[string]struct{})
	for _, v := range p.Vars {
		seen[v] = struct{}{}
	}
	for _, av := range avoids {
		if av != nil {
			for _, v := range av.Vars {
				seen[v] = struct{}{}
			}
		}
	}
	vars := make([]string, 0, len(seen))
	for v := range seen {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	if len(vars) == 0 {
		return map[string]*big.Rat{}
	}

	okPoint := func(env map[string]*big.Rat) bool {
		if p.Eval(env).Sign() == 0 {
			return false
		}
		for _, av := range avoids {
			if av != nil && av.Eval(env).Sign() == 0 {
				return false
			}
		}
		return true
	}

	// Deterministic candidates starting with small nonzero positive integers
	// so denominators are usually valid on the very first probe.
	cands := []int64{1, 2, -1, 3, -2, 4, 5, 0}
	if len(vars) <= 4 {
		env := make(map[string]*big.Rat, len(vars))
		var search func(idx int) bool
		search = func(idx int) bool {
			if idx == len(vars) {
				return okPoint(env)
			}
			for _, c := range cands {
				env[vars[idx]] = big.NewRat(c, 1)
				if search(idx + 1) {
					return true
				}
			}
			return false
		}
		if search(0) {
			return env
		}
	}

	// Deterministic LCG fallback for higher arity (no global rand state).
	var state uint64 = 0x9e3779b97f4a7c15
	nextInt := func() int64 {
		state = state*6364136223846793005 + 1442695040888963407
		return int64((state>>33)%13) + 1
	}
	for trial := 0; trial < 256; trial++ {
		env := make(map[string]*big.Rat, len(vars))
		for _, v := range vars {
			env[v] = big.NewRat(nextInt(), 1)
		}
		if okPoint(env) {
			return env
		}
	}
	return nil
}

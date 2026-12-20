package sym

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
	"unicode"
)

// ConstExpr is an immutable exact rational constant node.
type ConstExpr struct {
	Val *big.Rat
}

func (*ConstExpr) isExpr() {}

// VarExpr is an immutable symbolic variable node.
type VarExpr struct {
	Name string
}

func (*VarExpr) isExpr() {}

// AddExpr is an immutable canonical sum node (len(Terms) >= 2).
type AddExpr struct {
	Terms []Expr
}

func (*AddExpr) isExpr() {}

// MulExpr is an immutable canonical product node (len(Factors) >= 2).
type MulExpr struct {
	Factors []Expr
}

func (*MulExpr) isExpr() {}

// PowExpr is an immutable power node Base^Exp.
type PowExpr struct {
	Base Expr
	Exp  Expr
}

func (*PowExpr) isExpr() {}

// CallExpr is an immutable unary/n-ary builtin function call node.
// Supported functions: sin, cos, tan, exp, ln, sqrt, abs.
type CallExpr struct {
	Fn   string
	Args []Expr
}

func (*CallExpr) isExpr() {}

// Supported unary mathematical functions in the symbolic AST.
var supportedFuncs = map[string]int{
	"sin":  1,
	"cos":  1,
	"tan":  1,
	"exp":  1,
	"ln":   1,
	"sqrt": 1,
	"abs":  1,
}

var (
	ratZero = big.NewRat(0, 1)
	ratOne  = big.NewRat(1, 1)
	ratNeg1 = big.NewRat(-1, 1)
)

const maxConstPowFold = 10000
const maxDistributePow = 100

func cloneRat(r *big.Rat) *big.Rat {
	if r == nil {
		return new(big.Rat)
	}
	return new(big.Rat).Set(r)
}

func isRatInt(r *big.Rat) (int64, bool) {
	if r == nil || !r.IsInt() {
		return 0, false
	}
	n := r.Num()
	if !n.IsInt64() {
		return 0, false
	}
	return n.Int64(), true
}

func ratPowInt(base *big.Rat, exp int64) (*big.Rat, error) {
	if exp == 0 {
		return big.NewRat(1, 1), nil
	}
	if base.Sign() == 0 {
		if exp < 0 {
			return nil, errors.New("sym: division by zero in 0^negative")
		}
		return big.NewRat(0, 1), nil
	}
	if exp > maxConstPowFold || exp < -maxConstPowFold {
		return nil, fmt.Errorf("sym: constant exponent %d exceeds fold limit", exp)
	}
	absExp := exp
	if absExp < 0 {
		absExp = -absExp
	}
	num := new(big.Int).Exp(base.Num(), big.NewInt(absExp), nil)
	den := new(big.Int).Exp(base.Denom(), big.NewInt(absExp), nil)
	if exp < 0 {
		num, den = den, num
	}
	if den.Sign() < 0 {
		num.Neg(num)
		den.Neg(den)
	}
	return new(big.Rat).SetFrac(num, den), nil
}

// exactRatSqrt returns sqrt(r) if r >= 0 and both numerator and denominator are exact squares.
func exactRatSqrt(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	if r.Sign() == 0 {
		return big.NewRat(0, 1), true
	}
	num := r.Num()
	den := r.Denom()
	sn := new(big.Int).Sqrt(num)
	if new(big.Int).Mul(sn, sn).Cmp(num) != 0 {
		return nil, false
	}
	sd := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sd, sd).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sn, sd), true
}

// ConstInt returns a canonical rational constant expression for n.
func ConstInt(n int64) Expr {
	return &ConstExpr{Val: big.NewRat(n, 1)}
}

// ConstBigInt returns a canonical rational constant expression for n.
func ConstBigInt(n *big.Int) Expr {
	if n == nil {
		return ConstInt(0)
	}
	return &ConstExpr{Val: new(big.Rat).SetInt(n)}
}

// ConstRat returns a canonical immutable rational constant expression.
func ConstRat(r *big.Rat) Expr {
	return &ConstExpr{Val: cloneRat(r)}
}

// Var returns a symbolic variable expression.
func Var(name string) Expr {
	return &VarExpr{Name: name}
}

// IsConst returns the copied rational value if e is a *ConstExpr.
func IsConst(e Expr) (*big.Rat, bool) {
	c, ok := e.(*ConstExpr)
	if !ok {
		return nil, false
	}
	return cloneRat(c.Val), true
}

// AsVar returns the variable name if e is a *VarExpr.
func AsVar(e Expr) (string, bool) {
	v, ok := e.(*VarExpr)
	if !ok {
		return "", false
	}
	return v.Name, true
}

func exprRank(e Expr) int {
	switch e.(type) {
	case *ConstExpr:
		return 0
	case *VarExpr:
		return 1
	case *CallExpr:
		return 2
	case *PowExpr:
		return 3
	case *MulExpr:
		return 4
	case *AddExpr:
		return 5
	default:
		return 6
	}
}

// exprCmp defines a deterministic total ordering over canonical Expr nodes.
func exprCmp(a, b Expr) int {
	if a == nil && b == nil {
		return 0
	}
	if a == nil {
		return -1
	}
	if b == nil {
		return 1
	}
	ra, rb := exprRank(a), exprRank(b)
	if ra != rb {
		if ra < rb {
			return -1
		}
		return 1
	}
	switch x := a.(type) {
	case *ConstExpr:
		return x.Val.Cmp(b.(*ConstExpr).Val)
	case *VarExpr:
		return strings.Compare(x.Name, b.(*VarExpr).Name)
	case *CallExpr:
		y := b.(*CallExpr)
		if c := strings.Compare(x.Fn, y.Fn); c != 0 {
			return c
		}
		return sliceExprCmp(x.Args, y.Args)
	case *PowExpr:
		y := b.(*PowExpr)
		if c := exprCmp(x.Base, y.Base); c != 0 {
			return c
		}
		return exprCmp(x.Exp, y.Exp)
	case *MulExpr:
		return sliceExprCmp(x.Factors, b.(*MulExpr).Factors)
	case *AddExpr:
		return sliceExprCmp(x.Terms, b.(*AddExpr).Terms)
	default:
		return strings.Compare(a.String(), b.String())
	}
}

func sliceExprCmp(a, b []Expr) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if c := exprCmp(a[i], b[i]); c != 0 {
			return c
		}
	}
	if len(a) < len(b) {
		return -1
	}
	if len(a) > len(b) {
		return 1
	}
	return 0
}

// Equal reports structural equality of two canonical symbolic expressions.
func Equal(a, b Expr) bool {
	return exprCmp(a, b) == 0
}

func splitCoeffBody(e Expr) (*big.Rat, Expr) {
	if c, ok := e.(*ConstExpr); ok {
		return cloneRat(c.Val), nil
	}
	if m, ok := e.(*MulExpr); ok && len(m.Factors) > 0 {
		if c, ok := m.Factors[0].(*ConstExpr); ok {
			rest := m.Factors[1:]
			if len(rest) == 1 {
				return cloneRat(c.Val), rest[0]
			}
			cp := make([]Expr, len(rest))
			copy(cp, rest)
			return cloneRat(c.Val), &MulExpr{Factors: cp}
		}
	}
	return big.NewRat(1, 1), e
}

// Add constructs a canonical simplified sum.
func Add(args ...Expr) Expr {
	var flat []Expr
	var collect func(e Expr)
	collect = func(e Expr) {
		if e == nil {
			return
		}
		if a, ok := e.(*AddExpr); ok {
			for _, t := range a.Terms {
				collect(t)
			}
			return
		}
		flat = append(flat, e)
	}
	for _, a := range args {
		collect(a)
	}
	if len(flat) == 0 {
		return ConstInt(0)
	}

	type termGroup struct {
		coeff *big.Rat
		body  Expr
	}
	constSum := new(big.Rat)
	groups := make([]termGroup, 0, len(flat))
	for _, t := range flat {
		c, body := splitCoeffBody(t)
		if c.Sign() == 0 {
			continue
		}
		if body == nil {
			constSum.Add(constSum, c)
			continue
		}
		groups = append(groups, termGroup{coeff: c, body: body})
	}

	sort.Slice(groups, func(i, j int) bool {
		return exprCmp(groups[i].body, groups[j].body) < 0
	})

	terms := make([]Expr, 0, len(groups)+1)
	for i := 0; i < len(groups); {
		j := i + 1
		sum := cloneRat(groups[i].coeff)
		for j < len(groups) && exprCmp(groups[i].body, groups[j].body) == 0 {
			sum.Add(sum, groups[j].coeff)
			j++
		}
		if sum.Sign() != 0 {
			if sum.Cmp(ratOne) == 0 {
				terms = append(terms, groups[i].body)
			} else {
				terms = append(terms, mulNoConstFold(sum, groups[i].body))
			}
		}
		i = j
	}
	if constSum.Sign() != 0 {
		terms = append(terms, &ConstExpr{Val: constSum})
	}

	switch len(terms) {
	case 0:
		return ConstInt(0)
	case 1:
		return terms[0]
	default:
		return &AddExpr{Terms: terms}
	}
}

func mulNoConstFold(c *big.Rat, body Expr) Expr {
	if c.Sign() == 0 {
		return ConstInt(0)
	}
	if c.Cmp(ratOne) == 0 {
		return body
	}
	if m, ok := body.(*MulExpr); ok {
		out := make([]Expr, 0, len(m.Factors)+1)
		out = append(out, &ConstExpr{Val: cloneRat(c)})
		out = append(out, m.Factors...)
		return &MulExpr{Factors: out}
	}
	return &MulExpr{Factors: []Expr{&ConstExpr{Val: cloneRat(c)}, body}}
}

// Neg returns -a.
func Neg(a Expr) Expr {
	return Mul(ConstInt(-1), a)
}

// Sub returns a - b.
func Sub(a, b Expr) Expr {
	return Add(a, Neg(b))
}

// Mul constructs a canonical simplified product.
func Mul(args ...Expr) Expr {
	var flat []Expr
	var collect func(e Expr)
	collect = func(e Expr) {
		if e == nil {
			flat = append(flat, ConstInt(0))
			return
		}
		if m, ok := e.(*MulExpr); ok {
			for _, f := range m.Factors {
				collect(f)
			}
			return
		}
		flat = append(flat, e)
	}
	for _, a := range args {
		collect(a)
	}
	if len(flat) == 0 {
		return ConstInt(1)
	}

	coeff := big.NewRat(1, 1)
	type baseExp struct {
		base Expr
		exp  Expr
	}
	bases := make([]baseExp, 0, len(flat))
	for _, f := range flat {
		if c, ok := f.(*ConstExpr); ok {
			if c.Val.Sign() == 0 {
				return ConstInt(0)
			}
			coeff.Mul(coeff, c.Val)
			continue
		}
		if p, ok := f.(*PowExpr); ok {
			bases = append(bases, baseExp{base: p.Base, exp: p.Exp})
			continue
		}
		bases = append(bases, baseExp{base: f, exp: ConstInt(1)})
	}

	sort.Slice(bases, func(i, j int) bool {
		return exprCmp(bases[i].base, bases[j].base) < 0
	})

	factors := make([]Expr, 0, len(bases)+1)
	for i := 0; i < len(bases); {
		j := i + 1
		exps := []Expr{bases[i].exp}
		for j < len(bases) && exprCmp(bases[i].base, bases[j].base) == 0 {
			exps = append(exps, bases[j].exp)
			j++
		}
		var totalExp Expr
		if len(exps) == 1 {
			totalExp = exps[0]
		} else {
			totalExp = Add(exps...)
		}
		p := Pow(bases[i].base, totalExp)
		if c, ok := p.(*ConstExpr); ok {
			if c.Val.Sign() == 0 {
				return ConstInt(0)
			}
			coeff.Mul(coeff, c.Val)
		} else {
			factors = append(factors, p)
		}
		i = j
	}

	sort.Slice(factors, func(i, j int) bool {
		return exprCmp(factors[i], factors[j]) < 0
	})

	if coeff.Sign() == 0 {
		return ConstInt(0)
	}
	if coeff.Cmp(ratOne) != 0 {
		factors = append([]Expr{&ConstExpr{Val: coeff}}, factors...)
	}

	switch len(factors) {
	case 0:
		return ConstInt(1)
	case 1:
		return factors[0]
	default:
		return &MulExpr{Factors: factors}
	}
}

// Div returns a / b = a * b^(-1).
func Div(a, b Expr) Expr {
	if bc, ok := b.(*ConstExpr); ok && bc.Val.Sign() != 0 {
		inv := new(big.Rat).Inv(bc.Val)
		return Mul(a, &ConstExpr{Val: inv})
	}
	return Mul(a, Pow(b, ConstInt(-1)))
}

// Pow constructs a canonical power expression with sound simplifications only.
// Note: (x^2)^(1/2) is intentionally NOT simplified to x.
func Pow(base, exp Expr) Expr {
	if base == nil {
		base = ConstInt(0)
	}
	if exp == nil {
		exp = ConstInt(1)
	}

	ec, expIsConst := exp.(*ConstExpr)
	bc, baseIsConst := base.(*ConstExpr)

	if expIsConst {
		if ec.Val.Sign() == 0 {
			if baseIsConst && bc.Val.Sign() == 0 {
				// Leave 0^0 unsimplified only? In polynomial/Taylor rings 0^0 = 1.
				return ConstInt(1)
			}
			return ConstInt(1)
		}
		if ec.Val.Cmp(ratOne) == 0 {
			return base
		}
		if baseIsConst {
			if bc.Val.Cmp(ratOne) == 0 {
				return ConstInt(1)
			}
			if bc.Val.Sign() == 0 {
				if ec.Val.Sign() > 0 {
					return ConstInt(0)
				}
				return &PowExpr{Base: base, Exp: exp}
			}
			if n, ok := isRatInt(ec.Val); ok {
				if res, err := ratPowInt(bc.Val, n); err == nil {
					return &ConstExpr{Val: res}
				}
			}
		}
		// (b^e1)^e2 = b^(e1*e2) ONLY when both e1 and e2 are integers
		// (avoids unsound (x^2)^(1/2) -> x).
		if n2, ok2 := isRatInt(ec.Val); ok2 {
			if inner, ok := base.(*PowExpr); ok {
				if e1c, ok1 := inner.Exp.(*ConstExpr); ok1 {
					if n1, okInt := isRatInt(e1c.Val); okInt {
						if n1 >= 0 || n2 >= 0 {
							prod := new(big.Int).Mul(big.NewInt(n1), big.NewInt(n2))
							return Pow(inner.Base, ConstBigInt(prod))
						}
					}
				}
			}
			// (a*b)^n = a^n * b^n for bounded integer n (handles (-x)^2 = x^2 cleanly).
			if m, ok := base.(*MulExpr); ok && n2 >= -maxDistributePow && n2 <= maxDistributePow {
				parts := make([]Expr, len(m.Factors))
				for i, f := range m.Factors {
					parts[i] = Pow(f, exp)
				}
				return Mul(parts...)
			}
		}
	}

	return &PowExpr{Base: base, Exp: exp}
}

// PowInt returns base^n.
func PowInt(base Expr, n int) Expr {
	return Pow(base, ConstInt(int64(n)))
}

// Call constructs a canonical function call expression with sound constant folding.
// Note: sqrt(x^2) is intentionally NOT simplified to x.
func Call(fn string, args ...Expr) Expr {
	name := strings.ToLower(strings.TrimSpace(fn))
	cp := make([]Expr, len(args))
	copy(cp, args)
	if len(cp) == 1 {
		arg := cp[0]
		if c, ok := arg.(*ConstExpr); ok {
			switch name {
			case "sqrt":
				if s, ok := exactRatSqrt(c.Val); ok {
					return &ConstExpr{Val: s}
				}
			case "abs":
				if c.Val.Sign() < 0 {
					return &ConstExpr{Val: new(big.Rat).Abs(c.Val)}
				}
				return &ConstExpr{Val: cloneRat(c.Val)}
			case "exp":
				if c.Val.Sign() == 0 {
					return ConstInt(1)
				}
			case "ln":
				if c.Val.Cmp(ratOne) == 0 {
					return ConstInt(0)
				}
			case "sin", "tan":
				if c.Val.Sign() == 0 {
					return ConstInt(0)
				}
			case "cos":
				if c.Val.Sign() == 0 {
					return ConstInt(1)
				}
			}
		}
	}
	return &CallExpr{Fn: name, Args: cp}
}

// --- Formatting (round-trip parseable by ParseExpr) ---

func formatRat(r *big.Rat, wrapFrac, wrapNeg bool) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		s := r.Num().String()
		if wrapNeg && r.Sign() < 0 {
			return "(" + s + ")"
		}
		return s
	}
	s := r.RatString()
	if wrapFrac || (wrapNeg && r.Sign() < 0) {
		return "(" + s + ")"
	}
	return s
}

func (c *ConstExpr) String() string {
	return formatRat(c.Val, false, false)
}

func (v *VarExpr) String() string {
	return v.Name
}

func (c *CallExpr) String() string {
	parts := make([]string, len(c.Args))
	for i, a := range c.Args {
		parts[i] = a.String()
	}
	return c.Fn + "(" + strings.Join(parts, ", ") + ")"
}

func formatPowAtom(e Expr) string {
	switch x := e.(type) {
	case *ConstExpr:
		return formatRat(x.Val, true, true)
	case *VarExpr, *CallExpr:
		return x.String()
	default:
		return "(" + e.String() + ")"
	}
}

func (p *PowExpr) String() string {
	return formatPowAtom(p.Base) + "^" + formatPowAtom(p.Exp)
}

func formatMulFactor(e Expr, isFirst bool) string {
	switch x := e.(type) {
	case *AddExpr:
		return "(" + x.String() + ")"
	case *ConstExpr:
		return formatRat(x.Val, true, !isFirst)
	default:
		return e.String()
	}
}

func (m *MulExpr) String() string {
	if len(m.Factors) == 0 {
		return "1"
	}
	// Separate numerator and negative-constant-exponent denominator factors
	// so `a * b^(-1)` prints cleanly as `a/b` while keeping full round-trip fidelity.
	coeff := big.NewRat(1, 1)
	start := 0
	if c, ok := m.Factors[0].(*ConstExpr); ok {
		coeff = cloneRat(c.Val)
		start = 1
	}

	var num []Expr
	var den []Expr
	for _, f := range m.Factors[start:] {
		if p, ok := f.(*PowExpr); ok {
			if ec, ok := p.Exp.(*ConstExpr); ok && ec.Val.Sign() < 0 {
				negExp := new(big.Rat).Neg(ec.Val)
				if negExp.Cmp(ratOne) == 0 {
					den = append(den, p.Base)
				} else {
					den = append(den, &PowExpr{Base: p.Base, Exp: &ConstExpr{Val: negExp}})
				}
				continue
			}
		}
		num = append(num, f)
	}

	neg := false
	if coeff.Sign() < 0 {
		neg = true
		coeff.Abs(coeff)
	}

	numParts := make([]string, 0, len(num)+1)
	if !coeff.Num().IsInt64() || coeff.Num().Int64() != 1 || len(num) == 0 {
		numParts = append(numParts, coeff.Num().String())
	}
	for i, f := range num {
		numParts = append(numParts, formatMulFactor(f, i == 0 && len(numParts) == 0))
	}

	denParts := make([]string, 0, len(den)+1)
	if !coeff.Denom().IsInt64() || coeff.Denom().Int64() != 1 {
		denParts = append(denParts, coeff.Denom().String())
	}
	for i, f := range den {
		denParts = append(denParts, formatMulFactor(f, i == 0 && len(denParts) == 0))
	}

	var out strings.Builder
	if neg {
		out.WriteByte('-')
	}
	out.WriteString(strings.Join(numParts, "*"))
	if len(denParts) == 1 {
		out.WriteByte('/')
		out.WriteString(denParts[0])
	} else if len(denParts) > 1 {
		out.WriteString("/(")
		out.WriteString(strings.Join(denParts, "*"))
		out.WriteByte(')')
	}
	return out.String()
}

func isNegatedTerm(e Expr) (Expr, bool) {
	if c, ok := e.(*ConstExpr); ok && c.Val.Sign() < 0 {
		return &ConstExpr{Val: new(big.Rat).Abs(c.Val)}, true
	}
	if m, ok := e.(*MulExpr); ok && len(m.Factors) > 0 {
		if c, ok := m.Factors[0].(*ConstExpr); ok && c.Val.Sign() < 0 {
			absC := new(big.Rat).Abs(c.Val)
			if absC.Cmp(ratOne) == 0 {
				rest := m.Factors[1:]
				if len(rest) == 1 {
					return rest[0], true
				}
				cp := make([]Expr, len(rest))
				copy(cp, rest)
				return &MulExpr{Factors: cp}, true
			}
			cp := make([]Expr, len(m.Factors))
			copy(cp, m.Factors)
			cp[0] = &ConstExpr{Val: absC}
			return &MulExpr{Factors: cp}, true
		}
	}
	return nil, false
}

func (a *AddExpr) String() string {
	if len(a.Terms) == 0 {
		return "0"
	}
	var out strings.Builder
	out.WriteString(a.Terms[0].String())
	for _, t := range a.Terms[1:] {
		if pos, neg := isNegatedTerm(t); neg {
			out.WriteString(" - ")
			out.WriteString(pos.String())
		} else {
			out.WriteString(" + ")
			out.WriteString(t.String())
		}
	}
	return out.String()
}

// --- Traversal, Substitution & Evaluation ---

// Vars returns the sorted, deduplicated variable names occurring in e.
func Vars(e Expr) []string {
	seen := make(map[string]struct{})
	var walk func(Expr)
	walk = func(n Expr) {
		if n == nil {
			return
		}
		switch x := n.(type) {
		case *ConstExpr:
		case *VarExpr:
			seen[x.Name] = struct{}{}
		case *AddExpr:
			for _, t := range x.Terms {
				walk(t)
			}
		case *MulExpr:
			for _, f := range x.Factors {
				walk(f)
			}
		case *PowExpr:
			walk(x.Base)
			walk(x.Exp)
		case *CallExpr:
			for _, a := range x.Args {
				walk(a)
			}
		}
	}
	walk(e)
	out := make([]string, 0, len(seen))
	for k := range seen {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func containsVar(e Expr, name string) bool {
	if e == nil {
		return false
	}
	switch x := e.(type) {
	case *ConstExpr:
		return false
	case *VarExpr:
		return x.Name == name
	case *AddExpr:
		for _, t := range x.Terms {
			if containsVar(t, name) {
				return true
			}
		}
		return false
	case *MulExpr:
		for _, f := range x.Factors {
			if containsVar(f, name) {
				return true
			}
		}
		return false
	case *PowExpr:
		return containsVar(x.Base, name) || containsVar(x.Exp, name)
	case *CallExpr:
		for _, a := range x.Args {
			if containsVar(a, name) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

// Subst performs simultaneous substitution of variables in env into e.
func Subst(e Expr, env map[string]Expr) Expr {
	if e == nil {
		return ConstInt(0)
	}
	switch x := e.(type) {
	case *ConstExpr:
		return x
	case *VarExpr:
		if r, ok := env[x.Name]; ok && r != nil {
			return r
		}
		return x
	case *AddExpr:
		args := make([]Expr, len(x.Terms))
		for i, t := range x.Terms {
			args[i] = Subst(t, env)
		}
		return Add(args...)
	case *MulExpr:
		args := make([]Expr, len(x.Factors))
		for i, f := range x.Factors {
			args[i] = Subst(f, env)
		}
		return Mul(args...)
	case *PowExpr:
		return Pow(Subst(x.Base, env), Subst(x.Exp, env))
	case *CallExpr:
		args := make([]Expr, len(x.Args))
		for i, a := range x.Args {
			args[i] = Subst(a, env)
		}
		return Call(x.Fn, args...)
	default:
		return e
	}
}

// EvalFloat evaluates e numerically at env using IEEE-754 float64.
func EvalFloat(e Expr, env map[string]float64) (float64, error) {
	if e == nil {
		return 0, errors.New("sym: nil expression")
	}
	switch x := e.(type) {
	case *ConstExpr:
		f, _ := x.Val.Float64()
		return f, nil
	case *VarExpr:
		v, ok := env[x.Name]
		if !ok {
			return 0, fmt.Errorf("sym: unbound variable %q", x.Name)
		}
		return v, nil
	case *AddExpr:
		sum := 0.0
		for _, t := range x.Terms {
			v, err := EvalFloat(t, env)
			if err != nil {
				return 0, err
			}
			sum += v
		}
		return sum, nil
	case *MulExpr:
		prod := 1.0
		for _, f := range x.Factors {
			v, err := EvalFloat(f, env)
			if err != nil {
				return 0, err
			}
			prod *= v
		}
		return prod, nil
	case *PowExpr:
		b, err := EvalFloat(x.Base, env)
		if err != nil {
			return 0, err
		}
		ex, err := EvalFloat(x.Exp, env)
		if err != nil {
			return 0, err
		}
		if b == 0 && ex < 0 {
			return 0, errors.New("sym: division by zero in 0^negative")
		}
		res := math.Pow(b, ex)
		if math.IsNaN(res) || math.IsInf(res, 0) {
			return 0, fmt.Errorf("sym: non-finite result for %s", x.String())
		}
		return res, nil
	case *CallExpr:
		if len(x.Args) != 1 {
			return 0, fmt.Errorf("sym: function %q expects 1 argument, got %d", x.Fn, len(x.Args))
		}
		a, err := EvalFloat(x.Args[0], env)
		if err != nil {
			return 0, err
		}
		var res float64
		switch x.Fn {
		case "sin":
			res = math.Sin(a)
		case "cos":
			res = math.Cos(a)
		case "tan":
			res = math.Tan(a)
		case "exp":
			res = math.Exp(a)
		case "ln":
			if a <= 0 {
				return 0, fmt.Errorf("sym: domain error ln(%g)", a)
			}
			res = math.Log(a)
		case "sqrt":
			if a < 0 {
				return 0, fmt.Errorf("sym: domain error sqrt(%g)", a)
			}
			res = math.Sqrt(a)
		case "abs":
			res = math.Abs(a)
		default:
			return 0, fmt.Errorf("sym: unsupported function %q", x.Fn)
		}
		if math.IsNaN(res) || math.IsInf(res, 0) {
			return 0, fmt.Errorf("sym: non-finite result for %s", x.String())
		}
		return res, nil
	default:
		return 0, fmt.Errorf("sym: unknown expr node %T", e)
	}
}

// EvalRat evaluates e exactly over Q when possible.
func EvalRat(e Expr, env map[string]*big.Rat) (*big.Rat, error) {
	if e == nil {
		return nil, errors.New("sym: nil expression")
	}
	switch x := e.(type) {
	case *ConstExpr:
		return cloneRat(x.Val), nil
	case *VarExpr:
		v, ok := env[x.Name]
		if !ok || v == nil {
			return nil, fmt.Errorf("sym: unbound variable %q", x.Name)
		}
		return cloneRat(v), nil
	case *AddExpr:
		sum := new(big.Rat)
		for _, t := range x.Terms {
			v, err := EvalRat(t, env)
			if err != nil {
				return nil, err
			}
			sum.Add(sum, v)
		}
		return sum, nil
	case *MulExpr:
		prod := big.NewRat(1, 1)
		for _, f := range x.Factors {
			v, err := EvalRat(f, env)
			if err != nil {
				return nil, err
			}
			prod.Mul(prod, v)
		}
		return prod, nil
	case *PowExpr:
		b, err := EvalRat(x.Base, env)
		if err != nil {
			return nil, err
		}
		ex, err := EvalRat(x.Exp, env)
		if err != nil {
			return nil, err
		}
		n, ok := isRatInt(ex)
		if !ok {
			return nil, fmt.Errorf("sym: non-integer exponent %s in EvalRat", ex.RatString())
		}
		return ratPowInt(b, n)
	case *CallExpr:
		if len(x.Args) != 1 {
			return nil, fmt.Errorf("sym: function %q expects 1 argument, got %d", x.Fn, len(x.Args))
		}
		a, err := EvalRat(x.Args[0], env)
		if err != nil {
			return nil, err
		}
		switch x.Fn {
		case "abs":
			return new(big.Rat).Abs(a), nil
		case "sqrt":
			s, ok := exactRatSqrt(a)
			if !ok {
				return nil, fmt.Errorf("sym: irrational sqrt(%s) in EvalRat", a.RatString())
			}
			return s, nil
		default:
			return nil, fmt.Errorf("sym: function %q cannot be evaluated exactly over Q", x.Fn)
		}
	default:
		return nil, fmt.Errorf("sym: unknown expr node %T", e)
	}
}

// --- Recursive-Descent Expression Parser ---

type exprTokKind int

const (
	eTokEOF exprTokKind = iota
	eTokNum
	eTokIdent
	eTokPlus
	eTokMinus
	eTokStar
	eTokSlash
	eTokCaret
	eTokLParen
	eTokRParen
	eTokComma
)

type exprTok struct {
	kind exprTokKind
	text string
	pos  int
}

func lexSymExpr(s string) ([]exprTok, error) {
	var toks []exprTok
	i := 0
	for i < len(s) {
		ch := rune(s[i])
		if unicode.IsSpace(ch) {
			i++
			continue
		}
		switch s[i] {
		case '+':
			toks = append(toks, exprTok{eTokPlus, "+", i})
			i++
		case '-':
			toks = append(toks, exprTok{eTokMinus, "-", i})
			i++
		case '*':
			toks = append(toks, exprTok{eTokStar, "*", i})
			i++
		case '/':
			toks = append(toks, exprTok{eTokSlash, "/", i})
			i++
		case '^':
			toks = append(toks, exprTok{eTokCaret, "^", i})
			i++
		case '(':
			toks = append(toks, exprTok{eTokLParen, "(", i})
			i++
		case ')':
			toks = append(toks, exprTok{eTokRParen, ")", i})
			i++
		case ',':
			toks = append(toks, exprTok{eTokComma, ",", i})
			i++
		default:
			if s[i] >= '0' && s[i] <= '9' {
				start := i
				for i < len(s) && ((s[i] >= '0' && s[i] <= '9') || s[i] == '_') {
					i++
				}
				if i < len(s) && s[i] == '.' {
					i++
					if i >= len(s) || s[i] < '0' || s[i] > '9' {
						return nil, fmt.Errorf("sym: invalid decimal literal at offset %d", start)
					}
					for i < len(s) && ((s[i] >= '0' && s[i] <= '9') || s[i] == '_') {
						i++
					}
				}
				if i < len(s) && (s[i] == 'e' || s[i] == 'E') {
					i++
					if i < len(s) && (s[i] == '+' || s[i] == '-') {
						i++
					}
					expStart := i
					for i < len(s) && s[i] >= '0' && s[i] <= '9' {
						i++
					}
					if i == expStart {
						return nil, fmt.Errorf("sym: invalid exponent in number at offset %d", start)
					}
				}
				raw := strings.ReplaceAll(s[start:i], "_", "")
				toks = append(toks, exprTok{eTokNum, raw, start})
			} else if (s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z') || s[i] == '_' {
				start := i
				for i < len(s) && ((s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z') || (s[i] >= '0' && s[i] <= '9') || s[i] == '_') {
					i++
				}
				toks = append(toks, exprTok{eTokIdent, s[start:i], start})
			} else {
				return nil, fmt.Errorf("sym: unexpected character %q at offset %d", s[i], i)
			}
		}
	}
	toks = append(toks, exprTok{eTokEOF, "", len(s)})
	return toks, nil
}

type exprParser struct {
	toks []exprTok
	pos  int
}

func (p *exprParser) peek() exprTok {
	return p.toks[p.pos]
}

func (p *exprParser) next() exprTok {
	t := p.toks[p.pos]
	if p.pos < len(p.toks)-1 {
		p.pos++
	}
	return t
}

func (p *exprParser) parseAdd() (Expr, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	terms := []Expr{left}
	for {
		switch p.peek().kind {
		case eTokPlus:
			p.next()
			r, err := p.parseMul()
			if err != nil {
				return nil, err
			}
			terms = append(terms, r)
		case eTokMinus:
			p.next()
			r, err := p.parseMul()
			if err != nil {
				return nil, err
			}
			terms = append(terms, Neg(r))
		default:
			if len(terms) == 1 {
				return terms[0], nil
			}
			return Add(terms...), nil
		}
	}
}

func (p *exprParser) parseMul() (Expr, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	cur := left
	for {
		switch p.peek().kind {
		case eTokStar:
			p.next()
			r, err := p.parseUnary()
			if err != nil {
				return nil, err
			}
			cur = Mul(cur, r)
		case eTokSlash:
			p.next()
			r, err := p.parseUnary()
			if err != nil {
				return nil, err
			}
			cur = Div(cur, r)
		default:
			return cur, nil
		}
	}
}

// Precedence matches ARCHITECTURE.md §2.3:
// unary '-' is weaker than '^' so `-x^2 == -(x^2)`,
// and '^' is right-associative with unary allowed in RHS so `2^-3 == 2^(-3)`.
func (p *exprParser) parseUnary() (Expr, error) {
	switch p.peek().kind {
	case eTokMinus:
		p.next()
		e, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return Neg(e), nil
	case eTokPlus:
		p.next()
		return p.parseUnary()
	default:
		return p.parsePow()
	}
}

func (p *exprParser) parsePow() (Expr, error) {
	base, err := p.parsePrimary()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == eTokCaret {
		p.next()
		exp, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return Pow(base, exp), nil
	}
	return base, nil
}

func (p *exprParser) parsePrimary() (Expr, error) {
	t := p.peek()
	switch t.kind {
	case eTokNum:
		p.next()
		r, ok := new(big.Rat).SetString(t.text)
		if !ok {
			return nil, fmt.Errorf("sym: invalid numeric literal %q at offset %d", t.text, t.pos)
		}
		return ConstRat(r), nil
	case eTokIdent:
		p.next()
		if p.peek().kind == eTokLParen {
			p.next()
			fnName := strings.ToLower(t.text)
			arity, ok := supportedFuncs[fnName]
			if !ok {
				return nil, fmt.Errorf("sym: unknown function %q at offset %d", t.text, t.pos)
			}
			var args []Expr
			if p.peek().kind != eTokRParen {
				for {
					a, err := p.parseAdd()
					if err != nil {
						return nil, err
					}
					args = append(args, a)
					if p.peek().kind == eTokComma {
						p.next()
						continue
					}
					break
				}
			}
			if p.peek().kind != eTokRParen {
				return nil, fmt.Errorf("sym: expected ')' after %s( at offset %d", t.text, p.peek().pos)
			}
			p.next()
			if len(args) != arity {
				return nil, fmt.Errorf("sym: function %q expects %d argument(s), got %d", fnName, arity, len(args))
			}
			return Call(fnName, args...), nil
		}
		return Var(t.text), nil
	case eTokLParen:
		p.next()
		e, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != eTokRParen {
			return nil, fmt.Errorf("sym: expected ')' at offset %d", p.peek().pos)
		}
		p.next()
		return e, nil
	default:
		return nil, fmt.Errorf("sym: unexpected token %q at offset %d", t.text, t.pos)
	}
}

// ParseExpr parses a serialized mathematical expression into a canonical Expr.
func ParseExpr(s string) (Expr, error) {
	if strings.TrimSpace(s) == "" {
		return nil, errors.New("sym: empty expression")
	}
	toks, err := lexSymExpr(s)
	if err != nil {
		return nil, err
	}
	p := &exprParser{toks: toks}
	e, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != eTokEOF {
		t := p.peek()
		return nil, fmt.Errorf("sym: unexpected trailing token %q at offset %d", t.text, t.pos)
	}
	return e, nil
}

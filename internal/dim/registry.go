package dim

import (
	"fmt"
	"math/big"
	"strings"
	"unicode"
)

// Registry stores declared base dimensions, derived dimensions, and physical units.
type Registry struct {
	dims         map[string]Vec
	units        map[string]Unit
	customByName map[string]uint16
	customByID   map[uint16]string
	nextCustomID uint16
}

// NewRegistry returns a Registry preloaded with the 7 SI base dimensions,
// SI base units, common derived/prefixed units, and irrational-factor deg.
func NewRegistry() *Registry {
	r := &Registry{
		dims:         make(map[string]Vec),
		units:        make(map[string]Unit),
		customByName: make(map[string]uint16),
		customByID:   make(map[uint16]string),
		nextCustomID: 1,
	}

	// Preload 7 SI base dimensions.
	for i := 0; i < NumSI; i++ {
		r.dims[siNames[i]] = BaseSI(i)
	}

	dimL := BaseSI(L)
	dimM := BaseSI(M)
	dimT := BaseSI(T)
	dimI := BaseSI(I)
	dimTheta := BaseSI(Theta)
	dimN := BaseSI(N)
	dimJ := BaseSI(J)

	one := func() *big.Rat { return big.NewRat(1, 1) }

	// SI base units.
	r.mustUnit("m", dimL, one(), ConstNone)
	r.mustUnit("kg", dimM, one(), ConstNone)
	r.mustUnit("s", dimT, one(), ConstNone)
	r.mustUnit("A", dimI, one(), ConstNone)
	r.mustUnit("K", dimTheta, one(), ConstNone)
	r.mustUnit("mol", dimN, one(), ConstNone)
	r.mustUnit("cd", dimJ, one(), ConstNone)

	// SI derived units.
	dimNForce := dimM.Add(dimL).Sub(dimT.Scale(big.NewRat(2, 1)))
	dimEnergy := dimM.Add(dimL.Scale(big.NewRat(2, 1))).Sub(dimT.Scale(big.NewRat(2, 1)))
	dimPower := dimEnergy.Sub(dimT)
	dimPressure := dimNForce.Sub(dimL.Scale(big.NewRat(2, 1)))
	dimFreq := dimT.Neg()
	dimCharge := dimI.Add(dimT)
	dimVolt := dimPower.Sub(dimI)
	dimOhm := dimVolt.Sub(dimI)
	dimFarad := dimCharge.Sub(dimVolt)

	r.mustUnit("N", dimNForce, one(), ConstNone)
	r.mustUnit("kN", dimNForce, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("J", dimEnergy, one(), ConstNone)
	r.mustUnit("kJ", dimEnergy, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("W", dimPower, one(), ConstNone)
	r.mustUnit("kW", dimPower, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("Pa", dimPressure, one(), ConstNone)
	r.mustUnit("kPa", dimPressure, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("Hz", dimFreq, one(), ConstNone)
	r.mustUnit("kHz", dimFreq, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("MHz", dimFreq, big.NewRat(1_000_000, 1), ConstNone)
	r.mustUnit("C", dimCharge, one(), ConstNone)
	r.mustUnit("V", dimVolt, one(), ConstNone)
	r.mustUnit("Ohm", dimOhm, one(), ConstNone)
	r.mustUnit("F", dimFarad, one(), ConstNone)

	// Common prefixed & non-SI exact rational units.
	r.mustUnit("km", dimL, big.NewRat(1000, 1), ConstNone)
	r.mustUnit("cm", dimL, big.NewRat(1, 100), ConstNone)
	r.mustUnit("mm", dimL, big.NewRat(1, 1000), ConstNone)
	r.mustUnit("um", dimL, big.NewRat(1, 1_000_000), ConstNone)
	r.mustUnit("nm", dimL, big.NewRat(1, 1_000_000_000), ConstNone)
	r.mustUnit("g", dimM, big.NewRat(1, 1000), ConstNone)
	r.mustUnit("mg", dimM, big.NewRat(1, 1_000_000), ConstNone)
	r.mustUnit("ms", dimT, big.NewRat(1, 1000), ConstNone)
	r.mustUnit("us", dimT, big.NewRat(1, 1_000_000), ConstNone)
	r.mustUnit("ns", dimT, big.NewRat(1, 1_000_000_000), ConstNone)
	r.mustUnit("min", dimT, big.NewRat(60, 1), ConstNone)
	r.mustUnit("hr", dimT, big.NewRat(3600, 1), ConstNone)
	r.mustUnit("h", dimT, big.NewRat(3600, 1), ConstNone)
	r.mustUnit("mA", dimI, big.NewRat(1, 1000), ConstNone)
	r.mustUnit("inch", dimL, big.NewRat(254, 10000), ConstNone)
	r.mustUnit("ft", dimL, big.NewRat(3048, 10000), ConstNone)

	// Exact SI 2019 redefinition: 1 eV = 1.602176634e-19 J.
	evDen := new(big.Int).Exp(big.NewInt(10), big.NewInt(28), nil)
	evScale := new(big.Rat).SetFrac(big.NewInt(1602176634), evDen)
	r.mustUnit("eV", dimEnergy, evScale, ConstNone)

	// Dimensionless & angle units.
	r.mustUnit("1", Dimensionless(), one(), ConstNone)
	r.mustUnit("rad", Dimensionless(), one(), ConstNone)
	r.mustUnit("deg", Dimensionless(), big.NewRat(1, 180), ConstPi)

	return r
}

func (r *Registry) mustUnit(name string, d Vec, scale *big.Rat, factor ConstTag) {
	r.units[name] = Unit{
		Name:   name,
		Dim:    d.Canonical(),
		Scale:  new(big.Rat).Set(scale),
		Factor: factor,
	}
}

func cloneUnit(u Unit) Unit {
	var scale *big.Rat
	if u.Scale != nil {
		scale = new(big.Rat).Set(u.Scale)
	}
	return Unit{
		Name:   u.Name,
		Dim:    u.Dim.Canonical(),
		Scale:  scale,
		Factor: u.Factor,
	}
}

// DefineDim registers a named dimension expression vector.
func (r *Registry) DefineDim(name string, v Vec) error {
	if name == "" {
		return fmt.Errorf("dim: empty dimension name")
	}
	r.dims[name] = v.Canonical()
	return nil
}

// DefineCustomBase allocates a new unique custom base dimension and registers it.
func (r *Registry) DefineCustomBase(name string) (Vec, error) {
	if name == "" {
		return Vec{}, fmt.Errorf("dim: empty custom dimension name")
	}
	if _, exists := r.dims[name]; exists {
		return Vec{}, fmt.Errorf("dim: dimension %q already defined", name)
	}
	if r.nextCustomID == 0 {
		return Vec{}, fmt.Errorf("dim: custom base dimension ID space exhausted")
	}
	id := r.nextCustomID
	r.nextCustomID++
	v := CustomBase(id)
	r.customByName[name] = id
	r.customByID[id] = name
	r.dims[name] = v
	return v, nil
}

// CustomName returns the registered name for a custom base dimension ID.
func (r *Registry) CustomName(id uint16) (string, bool) {
	name, ok := r.customByID[id]
	return name, ok
}

// CustomNames returns a copy of the ID-to-name map for custom base dimensions.
func (r *Registry) CustomNames() map[uint16]string {
	if len(r.customByID) == 0 {
		return nil
	}
	out := make(map[uint16]string, len(r.customByID))
	for k, v := range r.customByID {
		out[k] = v
	}
	return out
}

// DefineUnit registers a named unit with a non-zero exact rational scale.
func (r *Registry) DefineUnit(name string, u Unit) error {
	if name == "" {
		return fmt.Errorf("dim: empty unit name")
	}
	if u.Scale == nil || u.Scale.Sign() == 0 {
		return fmt.Errorf("dim: unit %q requires a non-zero scale", name)
	}
	if u.Factor != ConstNone && u.Factor != ConstPi && u.Factor != ConstInvPi {
		return fmt.Errorf("dim: unit %q has unsupported constant tag %q", name, u.Factor)
	}
	cu := cloneUnit(u)
	cu.Name = name
	r.units[name] = cu
	return nil
}

// LookupDim returns the canonical dimension vector registered under name.
func (r *Registry) LookupDim(name string) (Vec, bool) {
	v, ok := r.dims[name]
	if !ok {
		return Vec{}, false
	}
	return v.Canonical(), true
}

// LookupUnit returns a defensive copy of the unit registered under name.
func (r *Registry) LookupUnit(name string) (Unit, bool) {
	u, ok := r.units[name]
	if !ok {
		return Unit{}, false
	}
	return cloneUnit(u), true
}

// ConvertFactor returns the exact conversion multiplier (ratio, tag) such that
// 1 [from] == ratio * tag [to]. Returns an error if dimensions mismatch.
func (r *Registry) ConvertFactor(from, to Unit) (*big.Rat, ConstTag, error) {
	if !from.Dim.Equal(to.Dim) {
		var names map[uint16]string
		if r != nil {
			names = r.customByID
		}
		return nil, ConstNone, fmt.Errorf(
			"dim: cannot convert %s (%s) to %s (%s): dim_diff=%v",
			from.Name, from.Dim.StringWithNames(names),
			to.Name, to.Dim.StringWithNames(names),
			from.Dim.DiffWithNames(to.Dim, names),
		)
	}
	if from.Scale == nil || from.Scale.Sign() == 0 {
		return nil, ConstNone, fmt.Errorf("dim: source unit %q has zero scale", from.Name)
	}
	if to.Scale == nil || to.Scale.Sign() == 0 {
		return nil, ConstNone, fmt.Errorf("dim: target unit %q has zero scale", to.Name)
	}
	ratio := new(big.Rat).Quo(from.Scale, to.Scale)
	pFrom := constTagPower(from.Factor)
	pTo := constTagPower(to.Factor)
	diff := pFrom - pTo
	switch diff {
	case 0:
		return ratio, ConstNone, nil
	case 1:
		return ratio, ConstPi, nil
	case -1:
		return ratio, ConstInvPi, nil
	default:
		return nil, ConstNone, fmt.Errorf("dim: unsupported irrational factor power pi^%d in conversion %s -> %s", diff, from.Name, to.Name)
	}
}

func constTagPower(tag ConstTag) int {
	switch tag {
	case ConstPi:
		return 1
	case ConstInvPi:
		return -1
	default:
		return 0
	}
}

// EvalDimExpr parses and evaluates a dimension expression such as "M * L^2 / T^2" or "L^(1/2)".
func (r *Registry) EvalDimExpr(expr string) (Vec, error) {
	p := &exprParser{src: expr}
	v, err := p.parseDimExpr(r)
	if err != nil {
		return Vec{}, err
	}
	p.skipWS()
	if p.pos != len(p.src) {
		return Vec{}, fmt.Errorf("dim: unexpected trailing input %q in dimension expression %q", p.src[p.pos:], expr)
	}
	return v.Canonical(), nil
}

// EvalUnitExpr parses and evaluates a unit expression such as "kg*m^2/s^2", "1000*m", or "1/s".
func (r *Registry) EvalUnitExpr(expr string) (Unit, error) {
	p := &exprParser{src: expr}
	eu, err := p.parseUnitExpr(r)
	if err != nil {
		return Unit{}, err
	}
	p.skipWS()
	if p.pos != len(p.src) {
		return Unit{}, fmt.Errorf("dim: unexpected trailing input %q in unit expression %q", p.src[p.pos:], expr)
	}
	var tag ConstTag
	switch eu.piPow {
	case 0:
		tag = ConstNone
	case 1:
		tag = ConstPi
	case -1:
		tag = ConstInvPi
	default:
		return Unit{}, fmt.Errorf("dim: unsupported irrational factor power pi^%d in unit expression %q", eu.piPow, expr)
	}
	return Unit{
		Name:   strings.TrimSpace(expr),
		Dim:    eu.dim.Canonical(),
		Scale:  eu.scale,
		Factor: tag,
	}, nil
}

type evalUnit struct {
	dim   Vec
	scale *big.Rat
	piPow int
}

type exprParser struct {
	src string
	pos int
}

func (p *exprParser) skipWS() {
	for p.pos < len(p.src) && unicode.IsSpace(rune(p.src[p.pos])) {
		p.pos++
	}
}

func (p *exprParser) peek() byte {
	p.skipWS()
	if p.pos >= len(p.src) {
		return 0
	}
	return p.src[p.pos]
}

func (p *exprParser) parseDimExpr(r *Registry) (Vec, error) {
	left, err := p.parseDimTerm(r)
	if err != nil {
		return Vec{}, err
	}
	for {
		ch := p.peek()
		if ch != '*' && ch != '/' {
			break
		}
		p.pos++
		right, err := p.parseDimTerm(r)
		if err != nil {
			return Vec{}, err
		}
		if ch == '*' {
			left = left.Add(right)
		} else {
			left = left.Sub(right)
		}
	}
	return left, nil
}

func (p *exprParser) parseDimTerm(r *Registry) (Vec, error) {
	ch := p.peek()
	if ch == 0 {
		return Vec{}, fmt.Errorf("dim: unexpected end of dimension expression %q", p.src)
	}
	var base Vec
	if ch == '(' {
		p.pos++
		var err error
		base, err = p.parseDimExpr(r)
		if err != nil {
			return Vec{}, err
		}
		if p.peek() != ')' {
			return Vec{}, fmt.Errorf("dim: missing ')' in dimension expression %q", p.src)
		}
		p.pos++
	} else if ch == '1' && (p.pos+1 >= len(p.src) || !isIdentCont(p.src[p.pos+1])) && (p.pos+1 >= len(p.src) || !isDigit(p.src[p.pos+1])) {
		p.pos++
		base = Dimensionless()
	} else if isIdentStart(ch) {
		name := p.parseIdent()
		v, ok := r.LookupDim(name)
		if !ok {
			return Vec{}, fmt.Errorf("dim: unknown dimension %q", name)
		}
		base = v
	} else {
		return Vec{}, fmt.Errorf("dim: unexpected character %q in dimension expression %q", ch, p.src)
	}

	if p.peek() == '^' {
		p.pos++
		exp, err := p.parseExponent()
		if err != nil {
			return Vec{}, err
		}
		base = base.Scale(exp)
	}
	return base, nil
}

func (p *exprParser) parseUnitExpr(r *Registry) (evalUnit, error) {
	left, err := p.parseUnitTerm(r)
	if err != nil {
		return evalUnit{}, err
	}
	for {
		ch := p.peek()
		if ch != '*' && ch != '/' {
			break
		}
		p.pos++
		right, err := p.parseUnitTerm(r)
		if err != nil {
			return evalUnit{}, err
		}
		if ch == '*' {
			left.dim = left.dim.Add(right.dim)
			left.scale = new(big.Rat).Mul(left.scale, right.scale)
			left.piPow += right.piPow
		} else {
			if right.scale.Sign() == 0 {
				return evalUnit{}, fmt.Errorf("dim: division by zero in unit expression %q", p.src)
			}
			left.dim = left.dim.Sub(right.dim)
			left.scale = new(big.Rat).Quo(left.scale, right.scale)
			left.piPow -= right.piPow
		}
	}
	return left, nil
}

func (p *exprParser) parseUnitTerm(r *Registry) (evalUnit, error) {
	ch := p.peek()
	if ch == 0 {
		return evalUnit{}, fmt.Errorf("dim: unexpected end of unit expression %q", p.src)
	}
	var base evalUnit
	switch {
	case ch == '(':
		p.pos++
		var err error
		base, err = p.parseUnitExpr(r)
		if err != nil {
			return evalUnit{}, err
		}
		if p.peek() != ')' {
			return evalUnit{}, fmt.Errorf("dim: missing ')' in unit expression %q", p.src)
		}
		p.pos++
	case isDigit(ch):
		num, err := p.parseNumber()
		if err != nil {
			return evalUnit{}, err
		}
		base = evalUnit{dim: Dimensionless(), scale: num, piPow: 0}
	case isIdentStart(ch):
		name := p.parseIdent()
		if u, ok := r.LookupUnit(name); ok {
			base = evalUnit{
				dim:   u.Dim,
				scale: u.Scale,
				piPow: constTagPower(u.Factor),
			}
		} else if name == "pi" {
			base = evalUnit{
				dim:   Dimensionless(),
				scale: big.NewRat(1, 1),
				piPow: 1,
			}
		} else {
			return evalUnit{}, fmt.Errorf("dim: unknown unit %q", name)
		}
	default:
		return evalUnit{}, fmt.Errorf("dim: unexpected character %q in unit expression %q", ch, p.src)
	}

	if p.peek() == '^' {
		p.pos++
		exp, err := p.parseExponent()
		if err != nil {
			return evalUnit{}, err
		}
		base.dim = base.dim.Scale(exp)
		newScale, err := ratPowExact(base.scale, exp)
		if err != nil {
			return evalUnit{}, err
		}
		base.scale = newScale
		if base.piPow != 0 {
			if !exp.IsInt() || !exp.Num().IsInt64() {
				return evalUnit{}, fmt.Errorf("dim: non-integer exponent %s on irrational unit factor pi", exp.RatString())
			}
			base.piPow *= int(exp.Num().Int64())
		}
	}
	return base, nil
}

func (p *exprParser) parseExponent() (*big.Rat, error) {
	if p.peek() == '(' {
		p.pos++
		r, err := p.parseSignedRat(true)
		if err != nil {
			return nil, err
		}
		if p.peek() != ')' {
			return nil, fmt.Errorf("dim: missing ')' in exponent in %q", p.src)
		}
		p.pos++
		return r, nil
	}
	return p.parseSignedRat(false)
}

func (p *exprParser) parseSignedRat(inParens bool) (*big.Rat, error) {
	p.skipWS()
	neg := false
	if p.pos < len(p.src) && p.src[p.pos] == '-' {
		neg = true
		p.pos++
	}
	numStr := p.parseDigits()
	if numStr == "" {
		return nil, fmt.Errorf("dim: expected integer exponent in %q", p.src)
	}
	num, ok := new(big.Int).SetString(numStr, 10)
	if !ok {
		return nil, fmt.Errorf("dim: invalid integer %q", numStr)
	}
	den := big.NewInt(1)
	if p.pos < len(p.src) && p.src[p.pos] == '/' {
		// Outside parentheses, only treat '/' as part of the rational exponent
		// if immediately followed by a digit (so "m^2/s^2" and "m^2 / 1000" parse as division).
		if inParens || (p.pos+1 < len(p.src) && isDigit(p.src[p.pos+1])) {
			p.pos++
			denStr := p.parseDigits()
			if denStr == "" {
				return nil, fmt.Errorf("dim: expected denominator integer in %q", p.src)
			}
			den, ok = new(big.Int).SetString(denStr, 10)
			if !ok || den.Sign() == 0 {
				return nil, fmt.Errorf("dim: invalid denominator %q", denStr)
			}
		}
	}
	if neg {
		num.Neg(num)
	}
	return new(big.Rat).SetFrac(num, den), nil
}

func (p *exprParser) parseNumber() (*big.Rat, error) {
	start := p.pos
	for p.pos < len(p.src) && (isDigit(p.src[p.pos]) || p.src[p.pos] == '.' || p.src[p.pos] == '_') {
		p.pos++
	}
	// Scientific notation e.g. 1e-3
	if p.pos < len(p.src) && (p.src[p.pos] == 'e' || p.src[p.pos] == 'E') {
		next := p.pos + 1
		if next < len(p.src) && (p.src[next] == '+' || p.src[next] == '-') {
			next++
		}
		if next < len(p.src) && isDigit(p.src[next]) {
			p.pos = next
			for p.pos < len(p.src) && isDigit(p.src[p.pos]) {
				p.pos++
			}
		}
	}
	raw := strings.ReplaceAll(p.src[start:p.pos], "_", "")
	rat, ok := new(big.Rat).SetString(raw)
	if !ok {
		return nil, fmt.Errorf("dim: invalid numeric factor %q in unit expression %q", raw, p.src)
	}
	return rat, nil
}

func (p *exprParser) parseDigits() string {
	start := p.pos
	for p.pos < len(p.src) && isDigit(p.src[p.pos]) {
		p.pos++
	}
	return p.src[start:p.pos]
}

func (p *exprParser) parseIdent() string {
	start := p.pos
	p.pos++
	for p.pos < len(p.src) && isIdentCont(p.src[p.pos]) {
		p.pos++
	}
	return p.src[start:p.pos]
}

func isDigit(b byte) bool {
	return b >= '0' && b <= '9'
}

func isIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isIdentCont(b byte) bool {
	return isIdentStart(b) || isDigit(b)
}

func ratPowExact(base, exp *big.Rat) (*big.Rat, error) {
	if exp.Sign() == 0 {
		if base.Sign() == 0 {
			return nil, fmt.Errorf("dim: 0^0 is undefined in unit expression")
		}
		return big.NewRat(1, 1), nil
	}
	if base.Sign() == 0 {
		if exp.Sign() < 0 {
			return nil, fmt.Errorf("dim: zero raised to negative power %s in unit expression", exp.RatString())
		}
		return big.NewRat(0, 1), nil
	}
	// Fast path: 1^(p/q) == 1 exactly.
	if base.Cmp(big.NewRat(1, 1)) == 0 {
		return big.NewRat(1, 1), nil
	}
	if exp.IsInt() {
		if !exp.Num().IsInt64() {
			return nil, fmt.Errorf("dim: exponent %s too large for unit scale", exp.RatString())
		}
		n := exp.Num().Int64()
		absN := n
		b := new(big.Rat).Set(base)
		if n < 0 {
			absN = -n
			b.Inv(b)
		}
		e := big.NewInt(absN)
		num := new(big.Int).Exp(b.Num(), e, nil)
		den := new(big.Int).Exp(b.Denom(), e, nil)
		return new(big.Rat).SetFrac(num, den), nil
	}
	// Non-integer rational exponent: require exact integer q-th root on numerator and denominator.
	if !exp.Denom().IsInt64() || !exp.Num().IsInt64() {
		return nil, fmt.Errorf("dim: rational exponent %s too large for unit scale", exp.RatString())
	}
	q := exp.Denom().Int64()
	p := exp.Num().Int64()
	if base.Sign() < 0 {
		return nil, fmt.Errorf("dim: negative unit scale %s raised to fractional exponent %s", base.RatString(), exp.RatString())
	}
	numRoot, ok := exactIntRoot(base.Num(), q)
	if !ok {
		return nil, fmt.Errorf("dim: irrational unit scale (%s)^(%s) cannot be represented exactly", base.RatString(), exp.RatString())
	}
	denRoot, ok := exactIntRoot(base.Denom(), q)
	if !ok {
		return nil, fmt.Errorf("dim: irrational unit scale (%s)^(%s) cannot be represented exactly", base.RatString(), exp.RatString())
	}
	root := new(big.Rat).SetFrac(numRoot, denRoot)
	return ratPowExact(root, big.NewRat(p, 1))
}

// exactIntRoot returns r such that r^q == x (x >= 0, q >= 1) if such an integer exists.
func exactIntRoot(x *big.Int, q int64) (*big.Int, bool) {
	if q == 1 || x.Sign() == 0 || x.Cmp(big.NewInt(1)) == 0 {
		return new(big.Int).Set(x), true
	}
	if q == 2 {
		r := new(big.Int).Sqrt(x)
		sq := new(big.Int).Mul(r, r)
		return r, sq.Cmp(x) == 0
	}
	// Binary search for integer q-th root.
	lo := big.NewInt(0)
	hi := new(big.Int).Lsh(big.NewInt(1), uint((x.BitLen()+int(q)-1)/int(q))+1)
	qe := big.NewInt(q)
	mid := new(big.Int)
	pow := new(big.Int)
	one := big.NewInt(1)
	for lo.Cmp(hi) <= 0 {
		mid.Add(lo, hi)
		mid.Rsh(mid, 1)
		pow.Exp(mid, qe, nil)
		switch pow.Cmp(x) {
		case 0:
			return mid, true
		case -1:
			lo.Add(mid, one)
		case 1:
			hi.Sub(mid, one)
		}
	}
	return nil, false
}

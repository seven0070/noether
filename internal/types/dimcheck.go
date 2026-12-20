package types

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"noether/internal/dim"
)

// siNames maps SI base dimension indices to canonical symbols.
var siNames = [dim.NumSI]string{"L", "M", "T", "I", "Theta", "N", "J"}

// siNameIndex maps SI base symbols to indices.
var siNameIndex = map[string]int{
	"L":     dim.L,
	"M":     dim.M,
	"T":     dim.T,
	"I":     dim.I,
	"Theta": dim.Theta,
	"N":     dim.N,
	"J":     dim.J,
}

// DimEnv tracks declared base dimensions, custom dimension aliases, units, and
// dimensions attached to symbolic variables (`sym q: Qty[m]`).
type DimEnv struct {
	BaseDims    map[string]uint16 // custom base dim name -> ID
	BaseIDNames map[uint16]string // custom base dim ID -> name
	NextBaseID  uint16
	DimAliases  map[string]dim.Vec // named dimension aliases (e.g. Force = M*L*T^-2)
	Units       map[string]dim.Vec // unit name -> dimension vector
	SymDims     map[string]dim.Vec // symbolic variable name -> dimension vector
}

// NewDimEnv creates a dimension environment preloaded with SI base and common derived units.
func NewDimEnv() *DimEnv {
	e := &DimEnv{
		BaseDims:    make(map[string]uint16),
		BaseIDNames: make(map[uint16]string),
		NextBaseID:  1,
		DimAliases:  make(map[string]dim.Vec),
		Units:       make(map[string]dim.Vec),
		SymDims:     make(map[string]dim.Vec),
	}

	// Predeclared SI base dimensions as aliases.
	for i, name := range siNames {
		e.DimAliases[name] = dimBasis(i)
	}

	// Useful derived dimension aliases.
	e.DimAliases["Length"] = dimBasis(dim.L)
	e.DimAliases["Mass"] = dimBasis(dim.M)
	e.DimAliases["Time"] = dimBasis(dim.T)
	e.DimAliases["Current"] = dimBasis(dim.I)
	e.DimAliases["Temperature"] = dimBasis(dim.Theta)
	e.DimAliases["Amount"] = dimBasis(dim.N)
	e.DimAliases["Luminosity"] = dimBasis(dim.J)
	e.DimAliases["Area"] = dimMake(2, 0, 0)
	e.DimAliases["Volume"] = dimMake(3, 0, 0)
	e.DimAliases["Velocity"] = dimMake(1, 0, -1)
	e.DimAliases["Speed"] = dimMake(1, 0, -1)
	e.DimAliases["Acceleration"] = dimMake(1, 0, -2)
	e.DimAliases["Force"] = dimMake(1, 1, -2)
	e.DimAliases["Energy"] = dimMake(2, 1, -2)
	e.DimAliases["Work"] = dimMake(2, 1, -2)
	e.DimAliases["Power"] = dimMake(2, 1, -3)
	e.DimAliases["Pressure"] = dimMake(-1, 1, -2)
	e.DimAliases["Frequency"] = dimMake(0, 0, -1)
	e.DimAliases["Momentum"] = dimMake(1, 1, -1)
	e.DimAliases["Action"] = dimMake(2, 1, -1)
	e.DimAliases["AngularMomentum"] = dimMake(2, 1, -1)
	e.DimAliases["Dimensionless"] = dim.Dimensionless()

	// Predeclared SI base units.
	e.Units["1"] = dim.Dimensionless()
	e.Units["rad"] = dim.Dimensionless()
	e.Units["deg"] = dim.Dimensionless()
	e.Units["m"] = dimBasis(dim.L)
	e.Units["km"] = dimBasis(dim.L)
	e.Units["cm"] = dimBasis(dim.L)
	e.Units["mm"] = dimBasis(dim.L)
	e.Units["um"] = dimBasis(dim.L)
	e.Units["nm"] = dimBasis(dim.L)
	e.Units["inch"] = dimBasis(dim.L)
	e.Units["ft"] = dimBasis(dim.L)
	e.Units["kg"] = dimBasis(dim.M)
	e.Units["g"] = dimBasis(dim.M)
	e.Units["mg"] = dimBasis(dim.M)
	e.Units["s"] = dimBasis(dim.T)
	e.Units["ms"] = dimBasis(dim.T)
	e.Units["us"] = dimBasis(dim.T)
	e.Units["ns"] = dimBasis(dim.T)
	e.Units["min"] = dimBasis(dim.T)
	e.Units["hr"] = dimBasis(dim.T)
	e.Units["h"] = dimBasis(dim.T)
	e.Units["A"] = dimBasis(dim.I)
	e.Units["mA"] = dimBasis(dim.I)
	e.Units["K"] = dimBasis(dim.Theta)
	e.Units["mol"] = dimBasis(dim.N)
	e.Units["cd"] = dimBasis(dim.J)

	// Common derived SI units.
	e.Units["N"] = dimMake(1, 1, -2) // kg*m/s^2
	e.Units["kN"] = dimMake(1, 1, -2)
	e.Units["J"] = dimMake(2, 1, -2) // kg*m^2/s^2
	e.Units["kJ"] = dimMake(2, 1, -2)
	e.Units["eV"] = dimMake(2, 1, -2)
	e.Units["W"] = dimMake(2, 1, -3) // J/s
	e.Units["kW"] = dimMake(2, 1, -3)
	e.Units["Pa"] = dimMake(-1, 1, -2) // N/m^2
	e.Units["kPa"] = dimMake(-1, 1, -2)
	e.Units["Hz"] = dimMake(0, 0, -1) // 1/s
	e.Units["kHz"] = dimMake(0, 0, -1)
	e.Units["MHz"] = dimMake(0, 0, -1)
	// Charge C = A*s
	cDim := dimBasis(dim.I)
	cDim = DimAdd(cDim, dimBasis(dim.T))
	e.Units["C"] = cDim
	// Voltage V = W/A = kg*m^2/(A*s^3)
	vDim := DimSub(dimMake(2, 1, -3), dimBasis(dim.I))
	e.Units["V"] = vDim
	// Resistance Ohm = V/A
	e.Units["Ohm"] = DimSub(vDim, dimBasis(dim.I))
	// Capacitance F = C/V
	e.Units["F"] = DimSub(cDim, vDim)
	return e
}

// DeclareBaseDim registers a new custom base dimension (e.g., `dimension Money = Money`).
func (e *DimEnv) DeclareBaseDim(name string) dim.Vec {
	if existing, ok := e.DimAliases[name]; ok {
		return existing
	}
	id := e.NextBaseID
	e.NextBaseID++
	e.BaseDims[name] = id
	e.BaseIDNames[id] = name
	v := dim.Vec{Custom: []dim.CustomDim{{ID: id, Exp: big.NewRat(1, 1)}}}
	e.DimAliases[name] = v
	return v
}

// DeclareDimAlias registers a named derived dimension.
func (e *DimEnv) DeclareDimAlias(name string, v dim.Vec) {
	e.DimAliases[name] = DimClone(v)
}

// DeclareUnit registers a named unit with dimension v.
func (e *DimEnv) DeclareUnit(name string, v dim.Vec) {
	e.Units[name] = DimClone(v)
}

// LookupDimName resolves an SI base dimension, alias, or unit name in a dimension expression.
func (e *DimEnv) LookupDimName(name string) (dim.Vec, bool) {
	if name == "1" {
		return dim.Dimensionless(), true
	}
	if idx, ok := siNameIndex[name]; ok {
		return dimBasis(idx), true
	}
	if e != nil {
		if v, ok := e.DimAliases[name]; ok {
			return DimClone(v), true
		}
		if v, ok := e.Units[name]; ok {
			return DimClone(v), true
		}
	}
	return dim.Dimensionless(), false
}

// LookupUnit resolves a unit name to its dimension vector.
func (e *DimEnv) LookupUnit(name string) (dim.Vec, bool) {
	if name == "1" {
		return dim.Dimensionless(), true
	}
	if e != nil {
		if v, ok := e.Units[name]; ok {
			return DimClone(v), true
		}
	}
	return dim.Dimensionless(), false
}

// ParseUnitExprString parses a simple unit expression like "m/s^2", "kg*m^2/s^2", "m^3/(kg*s^2)".
func (e *DimEnv) ParseUnitExprString(expr string) (dim.Vec, error) {
	expr = strings.TrimSpace(expr)
	if expr == "" || expr == "1" {
		return dim.Dimensionless(), nil
	}
	p := &miniDimParser{src: expr, env: e, isUnit: true}
	v, err := p.parseExpr()
	if err != nil {
		return dim.Dimensionless(), err
	}
	p.skipWS()
	if p.pos < len(p.src) {
		return dim.Dimensionless(), fmt.Errorf("unexpected token %q in unit expression %q", p.src[p.pos:], expr)
	}
	return v, nil
}

// ParseDimExprString parses a dimension expression like "M*L*T^-2" or "L^(1/2)".
func (e *DimEnv) ParseDimExprString(expr string) (dim.Vec, error) {
	expr = strings.TrimSpace(expr)
	if expr == "" || expr == "1" {
		return dim.Dimensionless(), nil
	}
	p := &miniDimParser{src: expr, env: e, isUnit: false}
	v, err := p.parseExpr()
	if err != nil {
		return dim.Dimensionless(), err
	}
	p.skipWS()
	if p.pos < len(p.src) {
		return dim.Dimensionless(), fmt.Errorf("unexpected token %q in dimension expression %q", p.src[p.pos:], expr)
	}
	return v, nil
}

type miniDimParser struct {
	src    string
	pos    int
	env    *DimEnv
	isUnit bool
}

func (p *miniDimParser) skipWS() {
	for p.pos < len(p.src) && (p.src[p.pos] == ' ' || p.src[p.pos] == '\t') {
		p.pos++
	}
}

func (p *miniDimParser) parseExpr() (dim.Vec, error) {
	left, err := p.parseTerm()
	if err != nil {
		return dim.Dimensionless(), err
	}
	for {
		p.skipWS()
		if p.pos >= len(p.src) {
			break
		}
		op := p.src[p.pos]
		if op != '*' && op != '/' {
			break
		}
		p.pos++
		right, err := p.parseTerm()
		if err != nil {
			return dim.Dimensionless(), err
		}
		if op == '*' {
			left = DimAdd(left, right)
		} else {
			left = DimSub(left, right)
		}
	}
	return left, nil
}

func (p *miniDimParser) parseTerm() (dim.Vec, error) {
	p.skipWS()
	if p.pos >= len(p.src) {
		return dim.Dimensionless(), fmt.Errorf("unexpected end of expression")
	}
	var base dim.Vec
	if p.src[p.pos] == '(' {
		p.pos++
		var err error
		base, err = p.parseExpr()
		if err != nil {
			return dim.Dimensionless(), err
		}
		p.skipWS()
		if p.pos >= len(p.src) || p.src[p.pos] != ')' {
			return dim.Dimensionless(), fmt.Errorf("expected ')'")
		}
		p.pos++
	} else if p.src[p.pos] == '1' && (p.pos+1 >= len(p.src) || !isIdentChar(p.src[p.pos+1])) {
		p.pos++
		base = dim.Dimensionless()
	} else {
		start := p.pos
		for p.pos < len(p.src) && isIdentChar(p.src[p.pos]) {
			p.pos++
		}
		name := p.src[start:p.pos]
		if name == "" {
			return dim.Dimensionless(), fmt.Errorf("expected identifier at %q", p.src[p.pos:])
		}
		var ok bool
		if p.isUnit {
			base, ok = p.env.LookupUnit(name)
		} else {
			base, ok = p.env.LookupDimName(name)
		}
		if !ok {
			return dim.Dimensionless(), fmt.Errorf("unknown %s %q", map[bool]string{true: "unit", false: "dimension"}[p.isUnit], name)
		}
	}

	p.skipWS()
	if p.pos < len(p.src) && p.src[p.pos] == '^' {
		p.pos++
		exp, err := p.parseSignedRat()
		if err != nil {
			return dim.Dimensionless(), err
		}
		base = DimScale(base, exp)
	}
	return base, nil
}

func (p *miniDimParser) parseSignedRat() (*big.Rat, error) {
	p.skipWS()
	paren := false
	if p.pos < len(p.src) && p.src[p.pos] == '(' {
		paren = true
		p.pos++
		p.skipWS()
	}
	neg := false
	if p.pos < len(p.src) && p.src[p.pos] == '-' {
		neg = true
		p.pos++
	} else if p.pos < len(p.src) && p.src[p.pos] == '+' {
		p.pos++
	}
	numStart := p.pos
	for p.pos < len(p.src) && p.src[p.pos] >= '0' && p.src[p.pos] <= '9' {
		p.pos++
	}
	if p.pos == numStart {
		return nil, fmt.Errorf("expected integer exponent")
	}
	numStr := p.src[numStart:p.pos]
	numInt, ok := new(big.Int).SetString(numStr, 10)
	if !ok {
		return nil, fmt.Errorf("invalid integer exponent %q", numStr)
	}
	if neg {
		numInt.Neg(numInt)
	}
	denInt := big.NewInt(1)
	p.skipWS()
	if paren && p.pos < len(p.src) && p.src[p.pos] == '/' {
		p.pos++
		p.skipWS()
		denStart := p.pos
		for p.pos < len(p.src) && p.src[p.pos] >= '0' && p.src[p.pos] <= '9' {
			p.pos++
		}
		if p.pos == denStart {
			return nil, fmt.Errorf("expected denominator in rational exponent")
		}
		denInt, ok = new(big.Int).SetString(p.src[denStart:p.pos], 10)
		if !ok || denInt.Sign() == 0 {
			return nil, fmt.Errorf("invalid denominator in rational exponent")
		}
	}
	if paren {
		p.skipWS()
		if p.pos >= len(p.src) || p.src[p.pos] != ')' {
			return nil, fmt.Errorf("expected ')' after rational exponent")
		}
		p.pos++
	}
	return new(big.Rat).SetFrac(numInt, denInt), nil
}

func isIdentChar(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

// --- Exact rational dimension vector helpers (work directly on dim.Vec fields) ---

func dimBasis(idx int) dim.Vec {
	var v dim.Vec
	v.SI[idx] = big.NewRat(1, 1)
	return v
}

func dimMake(l, m, t int64) dim.Vec {
	var v dim.Vec
	if l != 0 {
		v.SI[dim.L] = big.NewRat(l, 1)
	}
	if m != 0 {
		v.SI[dim.M] = big.NewRat(m, 1)
	}
	if t != 0 {
		v.SI[dim.T] = big.NewRat(t, 1)
	}
	return v
}

// DimClone returns a deep copy of a dim.Vec with zero entries removed.
func DimClone(v dim.Vec) dim.Vec {
	var out dim.Vec
	for i := 0; i < dim.NumSI; i++ {
		if !ratIsZero(v.SI[i]) {
			out.SI[i] = new(big.Rat).Set(v.SI[i])
		}
	}
	if len(v.Custom) > 0 {
		for _, c := range v.Custom {
			if !ratIsZero(c.Exp) {
				out.Custom = append(out.Custom, dim.CustomDim{ID: c.ID, Exp: new(big.Rat).Set(c.Exp)})
			}
		}
		sort.Slice(out.Custom, func(i, j int) bool { return out.Custom[i].ID < out.Custom[j].ID })
	}
	return out
}

// DimIsDimensionless reports whether all SI and custom exponents are zero.
func DimIsDimensionless(v dim.Vec) bool {
	for i := 0; i < dim.NumSI; i++ {
		if !ratIsZero(v.SI[i]) {
			return false
		}
	}
	for _, c := range v.Custom {
		if !ratIsZero(c.Exp) {
			return false
		}
	}
	return true
}

// DimEqual reports exact rational equality between two dimension vectors.
func DimEqual(a, b dim.Vec) bool {
	for i := 0; i < dim.NumSI; i++ {
		if !ratEq(a.SI[i], b.SI[i]) {
			return false
		}
	}
	ca := customMap(a.Custom)
	cb := customMap(b.Custom)
	if len(ca) != len(cb) {
		return false
	}
	for id, exp := range ca {
		if !ratEq(exp, cb[id]) {
			return false
		}
	}
	return true
}

// DimAdd adds two dimension vectors (multiplication of quantities).
func DimAdd(a, b dim.Vec) dim.Vec {
	var out dim.Vec
	for i := 0; i < dim.NumSI; i++ {
		sum := ratAdd(a.SI[i], b.SI[i])
		if !ratIsZero(sum) {
			out.SI[i] = sum
		}
	}
	cm := customMap(a.Custom)
	for _, c := range b.Custom {
		sum := ratAdd(cm[c.ID], c.Exp)
		if ratIsZero(sum) {
			delete(cm, c.ID)
		} else {
			cm[c.ID] = sum
		}
	}
	out.Custom = mapToCustom(cm)
	return out
}

// DimSub subtracts dimension vector b from a (division of quantities).
func DimSub(a, b dim.Vec) dim.Vec {
	var out dim.Vec
	for i := 0; i < dim.NumSI; i++ {
		diff := ratSub(a.SI[i], b.SI[i])
		if !ratIsZero(diff) {
			out.SI[i] = diff
		}
	}
	cm := customMap(a.Custom)
	for _, c := range b.Custom {
		diff := ratSub(cm[c.ID], c.Exp)
		if ratIsZero(diff) {
			delete(cm, c.ID)
		} else {
			cm[c.ID] = diff
		}
	}
	out.Custom = mapToCustom(cm)
	return out
}

// DimScale multiplies every exponent by rational factor r (pow / sqrt).
func DimScale(v dim.Vec, r *big.Rat) dim.Vec {
	if ratIsZero(r) {
		return dim.Dimensionless()
	}
	var out dim.Vec
	for i := 0; i < dim.NumSI; i++ {
		if !ratIsZero(v.SI[i]) {
			out.SI[i] = new(big.Rat).Mul(v.SI[i], r)
		}
	}
	for _, c := range v.Custom {
		if !ratIsZero(c.Exp) {
			prod := new(big.Rat).Mul(c.Exp, r)
			if !ratIsZero(prod) {
				out.Custom = append(out.Custom, dim.CustomDim{ID: c.ID, Exp: prod})
			}
		}
	}
	return out
}

// DimDiff computes expected - actual as a map of dimension symbol -> signed exponent string.
// For Kepler dropping `m` in `-G*M/|q|` vs `0.5*m*v^2`:
// expected (LHS) has M^1 and actual (RHS) has M^0, so DimDiff returns {"M": "+1"}.
func DimDiff(expected, actual dim.Vec) map[string]string {
	d := DimSub(expected, actual)
	if DimIsDimensionless(d) {
		return nil
	}
	out := make(map[string]string)
	for i := 0; i < dim.NumSI; i++ {
		if !ratIsZero(d.SI[i]) {
			out[siNames[i]] = formatSignedRat(d.SI[i])
		}
	}
	for _, c := range d.Custom {
		if !ratIsZero(c.Exp) {
			out[fmt.Sprintf("D%d", c.ID)] = formatSignedRat(c.Exp)
		}
	}
	return out
}

// DimString formats a dimension vector cleanly, e.g. "M*L*T^-2" or "1".
func DimString(v dim.Vec, env *DimEnv) string {
	if DimIsDimensionless(v) {
		return "1"
	}
	var parts []string
	for i := 0; i < dim.NumSI; i++ {
		if !ratIsZero(v.SI[i]) {
			s := siNames[i]
			if v.SI[i].Cmp(big.NewRat(1, 1)) != 0 {
				s += "^" + formatRatExp(v.SI[i])
			}
			parts = append(parts, s)
		}
	}
	for _, c := range v.Custom {
		if !ratIsZero(c.Exp) {
			name := fmt.Sprintf("D%d", c.ID)
			if env != nil {
				if n, ok := env.BaseIDNames[c.ID]; ok {
					name = n
				}
			}
			if c.Exp.Cmp(big.NewRat(1, 1)) != 0 {
				name += "^" + formatRatExp(c.Exp)
			}
			parts = append(parts, name)
		}
	}
	return strings.Join(parts, "*")
}

func formatSignedRat(r *big.Rat) string {
	s := r.RatString()
	if r.Sign() > 0 {
		return "+" + s
	}
	return s
}

func formatRatExp(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return "(" + r.RatString() + ")"
}

func dimMismatchHint(diff map[string]string) string {
	if len(diff) == 0 {
		return ""
	}
	keys := sortedMapKeys(diff)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = k + "^" + diff[k]
	}
	return "check missing/extra factor of dimension " + strings.Join(parts, "*")
}

func ratEq(a, b *big.Rat) bool {
	if ratIsZero(a) && ratIsZero(b) {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return a.Cmp(b) == 0
}

func ratAdd(a, b *big.Rat) *big.Rat {
	if ratIsZero(a) {
		return ratClone(b)
	}
	if ratIsZero(b) {
		return ratClone(a)
	}
	return new(big.Rat).Add(a, b)
}

func ratSub(a, b *big.Rat) *big.Rat {
	if ratIsZero(b) {
		return ratClone(a)
	}
	if ratIsZero(a) {
		return new(big.Rat).Neg(b)
	}
	return new(big.Rat).Sub(a, b)
}

func customMap(cs []dim.CustomDim) map[uint16]*big.Rat {
	m := make(map[uint16]*big.Rat, len(cs))
	for _, c := range cs {
		if !ratIsZero(c.Exp) {
			m[c.ID] = new(big.Rat).Set(c.Exp)
		}
	}
	return m
}

func mapToCustom(m map[uint16]*big.Rat) []dim.CustomDim {
	if len(m) == 0 {
		return nil
	}
	out := make([]dim.CustomDim, 0, len(m))
	for id, exp := range m {
		if !ratIsZero(exp) {
			out = append(out, dim.CustomDim{ID: id, Exp: exp})
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].ID < out[j].ID })
	return out
}

// TranscendentalBuiltins lists functions that strictly require dimensionless arguments.
var TranscendentalBuiltins = map[string]bool{
	"sin": true, "cos": true, "tan": true,
	"asin": true, "acos": true, "atan": true,
	"sinh": true, "cosh": true, "tanh": true,
	"exp": true, "ln": true, "log": true, "log2": true, "log10": true,
}

// CheckPoissonDims validates canonical pairs (q_i, p_i) all share uniform action
// dimension A = D_{q_i} + D_{p_i}, returning D_f + D_g - A.
func CheckPoissonDims(df, dg dim.Vec, dqs, dps []dim.Vec) (dim.Vec, *PromoError) {
	if len(dqs) != len(dps) {
		return dim.Dimensionless(), &PromoError{
			Code:    "E_ARITY",
			Message: fmt.Sprintf("poisson requires equal number of q and p coordinates (%d vs %d)", len(dqs), len(dps)),
		}
	}
	if len(dqs) == 0 {
		return dim.Dimensionless(), &PromoError{
			Code:    "E_ARITY",
			Message: "poisson requires at least one canonical coordinate pair (q, p)",
		}
	}
	action := DimAdd(dqs[0], dps[0])
	for i := 1; i < len(dqs); i++ {
		ai := DimAdd(dqs[i], dps[i])
		if !DimEqual(action, ai) {
			return dim.Dimensionless(), &PromoError{
				Code:    "E_DIM_MISMATCH",
				Message: fmt.Sprintf("poisson canonical pair %d action %s does not match pair 0 action %s", i, DimString(ai, nil), DimString(action, nil)),
				DimDiff: DimDiff(action, ai),
				Hint:    "all canonical pairs (q_i, p_i) must share the same action dimension [q_i]*[p_i]",
			}
		}
	}
	return DimSub(DimAdd(df, dg), action), nil
}

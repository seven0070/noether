package dim

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

var siNames = [NumSI]string{
	L:     "L",
	M:     "M",
	T:     "T",
	I:     "I",
	Theta: "Theta",
	N:     "N",
	J:     "J",
}

// siPrintOrder matches standard physics dimensional notation (e.g., M^1 L^2 T^-2).
var siPrintOrder = [NumSI]int{M, L, T, I, Theta, N, J}

func cloneRat(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	return new(big.Rat).Set(r)
}

func ratZero(r *big.Rat) bool {
	return r == nil || r.Sign() == 0
}

func ratEqual(a, b *big.Rat) bool {
	za := ratZero(a)
	zb := ratZero(b)
	if za && zb {
		return true
	}
	if za != zb {
		return false
	}
	return a.Cmp(b) == 0
}

func ratAdd(a, b *big.Rat) *big.Rat {
	if ratZero(a) {
		return cloneRat(b)
	}
	if ratZero(b) {
		return cloneRat(a)
	}
	res := new(big.Rat).Add(a, b)
	if res.Sign() == 0 {
		return nil
	}
	return res
}

func ratSub(a, b *big.Rat) *big.Rat {
	if ratZero(a) {
		return ratNeg(b)
	}
	if ratZero(b) {
		return cloneRat(a)
	}
	res := new(big.Rat).Sub(a, b)
	if res.Sign() == 0 {
		return nil
	}
	return res
}

func ratScale(a, s *big.Rat) *big.Rat {
	if ratZero(a) || ratZero(s) {
		return nil
	}
	res := new(big.Rat).Mul(a, s)
	if res.Sign() == 0 {
		return nil
	}
	return res
}

func ratNeg(a *big.Rat) *big.Rat {
	if ratZero(a) {
		return nil
	}
	return new(big.Rat).Neg(a)
}

func formatSignedRat(r *big.Rat) string {
	if r.Sign() > 0 {
		return "+" + r.RatString()
	}
	return r.RatString()
}

// Dimensionless returns the zero (dimensionless) Vec.
func Dimensionless() Vec {
	return Vec{}
}

// BaseSI returns the unit dimension vector for the given SI base index (L..J).
func BaseSI(idx int) Vec {
	if idx < 0 || idx >= NumSI {
		panic(fmt.Sprintf("dim: SI base index out of range: %d", idx))
	}
	var v Vec
	v.SI[idx] = big.NewRat(1, 1)
	return v
}

// BaseSIPow returns a single SI base dimension raised to a rational exponent.
func BaseSIPow(idx int, exp *big.Rat) Vec {
	if idx < 0 || idx >= NumSI {
		panic(fmt.Sprintf("dim: SI base index out of range: %d", idx))
	}
	var v Vec
	v.SI[idx] = cloneRat(exp)
	return v
}

// CustomBase returns the unit dimension vector for a user-defined base dimension ID.
func CustomBase(id uint16) Vec {
	return Vec{
		Custom: []CustomDim{{ID: id, Exp: big.NewRat(1, 1)}},
	}
}

// CustomBasePow returns a custom base dimension raised to a rational exponent.
func CustomBasePow(id uint16, exp *big.Rat) Vec {
	if ratZero(exp) {
		return Vec{}
	}
	return Vec{
		Custom: []CustomDim{{ID: id, Exp: cloneRat(exp)}},
	}
}

// Canonical returns a normalized copy of v with nil for zero SI entries,
// merged/sorted custom dimension entries, zero custom entries omitted,
// and freshly cloned reduced *big.Rat values.
func (v Vec) Canonical() Vec {
	var out Vec
	for i := 0; i < NumSI; i++ {
		out.SI[i] = cloneRat(v.SI[i])
	}
	if len(v.Custom) == 0 {
		return out
	}
	merged := make(map[uint16]*big.Rat, len(v.Custom))
	for _, c := range v.Custom {
		if ratZero(c.Exp) {
			continue
		}
		if cur, ok := merged[c.ID]; ok {
			sum := ratAdd(cur, c.Exp)
			if sum == nil {
				delete(merged, c.ID)
			} else {
				merged[c.ID] = sum
			}
		} else {
			merged[c.ID] = cloneRat(c.Exp)
		}
	}
	if len(merged) == 0 {
		return out
	}
	ids := make([]uint16, 0, len(merged))
	for id := range merged {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	out.Custom = make([]CustomDim, len(ids))
	for i, id := range ids {
		out.Custom[i] = CustomDim{ID: id, Exp: merged[id]}
	}
	return out
}

// IsDimensionless reports whether all dimension exponents are zero.
func (v Vec) IsDimensionless() bool {
	c := v.Canonical()
	for i := 0; i < NumSI; i++ {
		if c.SI[i] != nil {
			return false
		}
	}
	return len(c.Custom) == 0
}

// Equal reports exact rational equality between two dimension vectors.
func (v Vec) Equal(o Vec) bool {
	a := v.Canonical()
	b := o.Canonical()
	for i := 0; i < NumSI; i++ {
		if !ratEqual(a.SI[i], b.SI[i]) {
			return false
		}
	}
	if len(a.Custom) != len(b.Custom) {
		return false
	}
	for i := range a.Custom {
		if a.Custom[i].ID != b.Custom[i].ID || !ratEqual(a.Custom[i].Exp, b.Custom[i].Exp) {
			return false
		}
	}
	return true
}

// Add returns the dimension vector of a product (exponent addition).
func (v Vec) Add(o Vec) Vec {
	a := v.Canonical()
	b := o.Canonical()
	var out Vec
	for i := 0; i < NumSI; i++ {
		out.SI[i] = ratAdd(a.SI[i], b.SI[i])
	}
	out.Custom = mergeCustom(a.Custom, b.Custom, false)
	return out
}

// Sub returns the dimension vector of a quotient (exponent subtraction: v - o).
func (v Vec) Sub(o Vec) Vec {
	a := v.Canonical()
	b := o.Canonical()
	var out Vec
	for i := 0; i < NumSI; i++ {
		out.SI[i] = ratSub(a.SI[i], b.SI[i])
	}
	out.Custom = mergeCustom(a.Custom, b.Custom, true)
	return out
}

func mergeCustom(a, b []CustomDim, sub bool) []CustomDim {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make([]CustomDim, 0, len(a)+len(b))
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		switch {
		case a[i].ID < b[j].ID:
			out = append(out, CustomDim{ID: a[i].ID, Exp: cloneRat(a[i].Exp)})
			i++
		case a[i].ID > b[j].ID:
			var exp *big.Rat
			if sub {
				exp = ratNeg(b[j].Exp)
			} else {
				exp = cloneRat(b[j].Exp)
			}
			out = append(out, CustomDim{ID: b[j].ID, Exp: exp})
			j++
		default:
			var exp *big.Rat
			if sub {
				exp = ratSub(a[i].Exp, b[j].Exp)
			} else {
				exp = ratAdd(a[i].Exp, b[j].Exp)
			}
			if exp != nil {
				out = append(out, CustomDim{ID: a[i].ID, Exp: exp})
			}
			i++
			j++
		}
	}
	for ; i < len(a); i++ {
		out = append(out, CustomDim{ID: a[i].ID, Exp: cloneRat(a[i].Exp)})
	}
	for ; j < len(b); j++ {
		var exp *big.Rat
		if sub {
			exp = ratNeg(b[j].Exp)
		} else {
			exp = cloneRat(b[j].Exp)
		}
		out = append(out, CustomDim{ID: b[j].ID, Exp: exp})
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// Scale multiplies every exponent in v by the rational scalar r.
func (v Vec) Scale(r *big.Rat) Vec {
	if ratZero(r) {
		return Vec{}
	}
	c := v.Canonical()
	var out Vec
	for i := 0; i < NumSI; i++ {
		out.SI[i] = ratScale(c.SI[i], r)
	}
	if len(c.Custom) > 0 {
		out.Custom = make([]CustomDim, 0, len(c.Custom))
		for _, cd := range c.Custom {
			if e := ratScale(cd.Exp, r); e != nil {
				out.Custom = append(out.Custom, CustomDim{ID: cd.ID, Exp: e})
			}
		}
		if len(out.Custom) == 0 {
			out.Custom = nil
		}
	}
	return out
}

// Neg returns the dimension vector of the reciprocal (negates all exponents).
func (v Vec) Neg() Vec {
	c := v.Canonical()
	var out Vec
	for i := 0; i < NumSI; i++ {
		out.SI[i] = ratNeg(c.SI[i])
	}
	if len(c.Custom) > 0 {
		out.Custom = make([]CustomDim, len(c.Custom))
		for i, cd := range c.Custom {
			out.Custom[i] = CustomDim{ID: cd.ID, Exp: ratNeg(cd.Exp)}
		}
	}
	return out
}

// Diff returns the exact per-dimension exponent differences (v - o) as signed
// rational strings, e.g. map[string]string{"M": "+1"}. Returns nil if equal.
func (v Vec) Diff(o Vec) map[string]string {
	return v.DiffWithNames(o, nil)
}

// DiffWithNames is like Diff, using customNames to label custom base dimensions when available.
func (v Vec) DiffWithNames(o Vec, customNames map[uint16]string) map[string]string {
	d := v.Sub(o)
	var out map[string]string
	for _, idx := range siPrintOrder {
		if d.SI[idx] != nil {
			if out == nil {
				out = make(map[string]string)
			}
			out[siNames[idx]] = formatSignedRat(d.SI[idx])
		}
	}
	for _, cd := range d.Custom {
		if out == nil {
			out = make(map[string]string)
		}
		name, ok := customNames[cd.ID]
		if !ok || name == "" {
			name = fmt.Sprintf("custom#%d", cd.ID)
		}
		out[name] = formatSignedRat(cd.Exp)
	}
	return out
}

// String formats v in canonical physics order, e.g. "M^1 L^2 T^-2" or "1".
func (v Vec) String() string {
	return v.StringWithNames(nil)
}

// StringWithNames formats v using customNames for custom base dimensions when available.
func (v Vec) StringWithNames(customNames map[uint16]string) string {
	c := v.Canonical()
	var parts []string
	for _, idx := range siPrintOrder {
		if c.SI[idx] != nil {
			parts = append(parts, fmt.Sprintf("%s^%s", siNames[idx], c.SI[idx].RatString()))
		}
	}
	for _, cd := range c.Custom {
		name, ok := customNames[cd.ID]
		if !ok || name == "" {
			name = fmt.Sprintf("custom#%d", cd.ID)
		}
		parts = append(parts, fmt.Sprintf("%s^%s", name, cd.Exp.RatString()))
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " ")
}

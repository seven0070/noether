package num

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strconv"
)

var (
	errDivByZero   = errors.New("num: division by zero")
	errNegExp      = errors.New("num: negative exponent for integer power")
	errNonPosMod   = errors.New("num: modulus must be positive")
	errNoModInv    = errors.New("num: modular inverse does not exist")
	errIntOverflow = errors.New("num: integer overflows int64")
	errInvalidInt  = errors.New("num: invalid integer literal")
	errInvalidRat  = errors.New("num: invalid rational literal")
	errInvalidDec  = errors.New("num: invalid decimal literal")
	errNonPosILog2 = errors.New("num: ilog2 requires positive integer")
	errNonFiniteF  = errors.New("num: float64 is not finite")
	errExpLimit    = errors.New("num: exponent exceeds safe limit")
)

const (
	maxPowExp   int64 = 1_000_000
	maxDecPow10 int64 = 100_000
	maxPowBits  int64 = 16_000_000
)

var (
	bigZero   = big.NewInt(0)
	bigOne    = big.NewInt(1)
	bigNegOne = big.NewInt(-1)
	bigTwo    = big.NewInt(2)
	bigThree  = big.NewInt(3)
)

// bigVal returns a non-nil read-only *big.Int view (0 for nil receivers).
func (a *Int) bigVal() *big.Int {
	if a == nil || a.V == nil {
		return bigZero
	}
	return a.V
}

// NewIntFromBig wraps a defensive copy of v.
func NewIntFromBig(v *big.Int) *Int {
	if v == nil {
		return NewInt(0)
	}
	return &Int{V: new(big.Int).Set(v)}
}

// NewIntFromUint64 wraps u as an exact Int.
func NewIntFromUint64(u uint64) *Int {
	return &Int{V: new(big.Int).SetUint64(u)}
}

// IntFromString parses an arbitrary-precision integer (supports sign, _, 0x, 0b, 0o).
func IntFromString(s string) (*Int, error) {
	cleaned := stripSpacesAndUnderscores(s)
	if cleaned == "" {
		return nil, fmt.Errorf("%w: %q", errInvalidInt, s)
	}
	// Validate strict syntax: optional sign, optional base prefix, non-empty digits.
	i := 0
	if cleaned[i] == '+' || cleaned[i] == '-' {
		i++
	}
	if i >= len(cleaned) {
		return nil, fmt.Errorf("%w: %q", errInvalidInt, s)
	}
	base := 10
	digitsStart := i
	if len(cleaned)-i >= 2 && cleaned[i] == '0' {
		switch cleaned[i+1] {
		case 'x', 'X':
			base = 16
			digitsStart = i + 2
		case 'b', 'B':
			base = 2
			digitsStart = i + 2
		case 'o', 'O':
			base = 8
			digitsStart = i + 2
		}
	}
	if digitsStart >= len(cleaned) {
		return nil, fmt.Errorf("%w: %q", errInvalidInt, s)
	}
	var raw []byte
	if cleaned[0] == '-' {
		raw = append(raw, '-')
	}
	raw = append(raw, cleaned[digitsStart:]...)
	v, ok := new(big.Int).SetString(string(raw), base)
	if !ok {
		return nil, fmt.Errorf("%w: %q", errInvalidInt, s)
	}
	return &Int{V: v}, nil
}

// FromString parses s into a new Int (method convenience wrapper matching IntFromString).
func (*Int) FromString(s string) (*Int, error) {
	return IntFromString(s)
}

// ToBigInt returns a defensive copy of the underlying *big.Int.
func (a *Int) ToBigInt() *big.Int {
	return new(big.Int).Set(a.bigVal())
}

// ToInt64 converts a to int64, returning an error if out of range.
func (a *Int) ToInt64() (int64, error) {
	v := a.bigVal()
	if !v.IsInt64() {
		return 0, fmt.Errorf("%w: %s", errIntOverflow, v.String())
	}
	return v.Int64(), nil
}

// Add returns a + b.
func (a *Int) Add(b *Int) *Int {
	return &Int{V: new(big.Int).Add(a.bigVal(), b.bigVal())}
}

// Sub returns a - b.
func (a *Int) Sub(b *Int) *Int {
	return &Int{V: new(big.Int).Sub(a.bigVal(), b.bigVal())}
}

// Mul returns a * b.
func (a *Int) Mul(b *Int) *Int {
	return &Int{V: new(big.Int).Mul(a.bigVal(), b.bigVal())}
}

// Quo returns truncated integer quotient (toward zero), matching Go Quo.
func (a *Int) Quo(b *Int) (*Int, error) {
	bv := b.bigVal()
	if bv.Sign() == 0 {
		return nil, errDivByZero
	}
	return &Int{V: new(big.Int).Quo(a.bigVal(), bv)}, nil
}

// Rem returns truncated remainder matching Quo: Quo(a,b)*b + Rem(a,b) == a.
func (a *Int) Rem(b *Int) (*Int, error) {
	bv := b.bigVal()
	if bv.Sign() == 0 {
		return nil, errDivByZero
	}
	return &Int{V: new(big.Int).Rem(a.bigVal(), bv)}, nil
}

// FloorDiv returns floor(a / b) rounded toward -infinity.
func (a *Int) FloorDiv(b *Int) (*Int, error) {
	av, bv := a.bigVal(), b.bigVal()
	if bv.Sign() == 0 {
		return nil, errDivByZero
	}
	q, r := new(big.Int).QuoRem(av, bv, new(big.Int))
	if r.Sign() != 0 && (av.Sign() < 0) != (bv.Sign() < 0) {
		q.Sub(q, bigOne)
	}
	return &Int{V: q}, nil
}

// Mod returns floored remainder matching FloorDiv: FloorDiv(a,b)*b + Mod(a,b) == a.
// When b > 0, 0 <= Mod(a,b) < b.
func (a *Int) Mod(b *Int) (*Int, error) {
	av, bv := a.bigVal(), b.bigVal()
	if bv.Sign() == 0 {
		return nil, errDivByZero
	}
	_, r := new(big.Int).QuoRem(av, bv, new(big.Int))
	if r.Sign() != 0 && (av.Sign() < 0) != (bv.Sign() < 0) {
		r.Add(r, bv)
	}
	return &Int{V: r}, nil
}

// Pow returns a^e for non-negative e (0^0 == 1).
func (a *Int) Pow(e *Int) (*Int, error) {
	ev := e.bigVal()
	if ev.Sign() < 0 {
		return nil, fmt.Errorf("%w: %s", errNegExp, ev.String())
	}
	if ev.Sign() == 0 {
		return NewInt(1), nil
	}
	av := a.bigVal()
	if av.Sign() == 0 {
		return NewInt(0), nil
	}
	if av.Cmp(bigOne) == 0 {
		return NewInt(1), nil
	}
	if av.Cmp(bigNegOne) == 0 {
		if ev.Bit(0) == 0 {
			return NewInt(1), nil
		}
		return NewInt(-1), nil
	}
	if !ev.IsInt64() || ev.Int64() > maxPowExp {
		return nil, fmt.Errorf("%w: %s exceeds %d", errExpLimit, ev.String(), maxPowExp)
	}
	e64 := ev.Int64()
	if av.BitLen() > 1 && int64(av.BitLen()-1) > maxPowBits/e64 {
		return nil, fmt.Errorf("%w: result bit length exceeds %d", errExpLimit, maxPowBits)
	}
	return &Int{V: new(big.Int).Exp(av, ev, nil)}, nil
}

// Neg returns -a.
func (a *Int) Neg() *Int {
	return &Int{V: new(big.Int).Neg(a.bigVal())}
}

// Abs returns |a|.
func (a *Int) Abs() *Int {
	return &Int{V: new(big.Int).Abs(a.bigVal())}
}

// Cmp returns -1 if a < b, 0 if a == b, +1 if a > b.
func (a *Int) Cmp(b *Int) int {
	return a.bigVal().Cmp(b.bigVal())
}

// Equal reports whether a == b.
func (a *Int) Equal(b *Int) bool {
	return a.bigVal().Cmp(b.bigVal()) == 0
}

// Sign returns -1, 0, or +1.
func (a *Int) Sign() int {
	return a.bigVal().Sign()
}

// IsZero reports whether a == 0.
func (a *Int) IsZero() bool {
	return a.bigVal().Sign() == 0
}

// GCD returns the non-negative greatest common divisor of a and b (GCD(0,0) == 0).
func (a *Int) GCD(b *Int) *Int {
	av := new(big.Int).Abs(a.bigVal())
	bv := new(big.Int).Abs(b.bigVal())
	if av.Sign() == 0 {
		return &Int{V: bv}
	}
	if bv.Sign() == 0 {
		return &Int{V: av}
	}
	return &Int{V: new(big.Int).GCD(nil, nil, av, bv)}
}

// XGCD returns (g, x, y) with g >= 0 such that a*x + b*y == g.
func (a *Int) XGCD(b *Int) (g, x, y *Int) {
	av, bv := a.bigVal(), b.bigVal()
	if av.Sign() == 0 && bv.Sign() == 0 {
		return NewInt(0), NewInt(0), NewInt(0)
	}
	absA := new(big.Int).Abs(av)
	absB := new(big.Int).Abs(bv)
	gv := new(big.Int)
	xv := new(big.Int)
	yv := new(big.Int)
	gv.GCD(xv, yv, absA, absB)
	if av.Sign() < 0 {
		xv.Neg(xv)
	}
	if bv.Sign() < 0 {
		yv.Neg(yv)
	}
	return &Int{V: gv}, &Int{V: xv}, &Int{V: yv}
}

// ModInv returns x in [0, m-1] such that a*x == 1 (mod m), for m > 0 and gcd(a, m) == 1.
func (a *Int) ModInv(m *Int) (*Int, error) {
	mv := m.bigVal()
	if mv.Sign() <= 0 {
		return nil, errNonPosMod
	}
	if mv.Cmp(bigOne) == 0 {
		return NewInt(0), nil
	}
	inv := new(big.Int).ModInverse(a.bigVal(), mv)
	if inv == nil {
		return nil, fmt.Errorf("%w: gcd(%s, %s) != 1", errNoModInv, a.bigVal().String(), mv.String())
	}
	return &Int{V: inv}, nil
}

// PowMod returns a^e mod m in [0, m-1] for m > 0.
// For e < 0, computes ModInv(a, m)^(-e) mod m.
func (a *Int) PowMod(e, m *Int) (*Int, error) {
	mv := m.bigVal()
	if mv.Sign() <= 0 {
		return nil, errNonPosMod
	}
	if mv.Cmp(bigOne) == 0 {
		return NewInt(0), nil
	}
	av := new(big.Int).Mod(a.bigVal(), mv)
	ev := e.bigVal()
	if ev.Sign() < 0 {
		inv := new(big.Int).ModInverse(av, mv)
		if inv == nil {
			return nil, fmt.Errorf("%w: cannot raise non-invertible %s to negative power mod %s", errNoModInv, a.bigVal().String(), mv.String())
		}
		absE := new(big.Int).Neg(ev)
		return &Int{V: new(big.Int).Exp(inv, absE, mv)}, nil
	}
	return &Int{V: new(big.Int).Exp(av, ev, mv)}, nil
}

// ILog2 returns floor(log2(a)) for a >= 1.
func (a *Int) ILog2() (int, error) {
	av := a.bigVal()
	if av.Sign() <= 0 {
		return 0, fmt.Errorf("%w: got %s", errNonPosILog2, av.String())
	}
	return av.BitLen() - 1, nil
}

// Rat converts a exactly to a/1.
func (a *Int) Rat() *Rat {
	return &Rat{V: new(big.Rat).SetInt(a.bigVal())}
}

// Rat helpers and methods.

func (a *Rat) bigVal() *big.Rat {
	if a == nil || a.V == nil {
		return new(big.Rat)
	}
	return a.V
}

// NewRatChecked constructs a canonical Rat p/q, returning an error if q == 0.
func NewRatChecked(p, q int64) (*Rat, error) {
	if q == 0 {
		return nil, errDivByZero
	}
	return &Rat{V: big.NewRat(p, q)}, nil
}

// NewRatFromBig wraps a defensive copy of v.
func NewRatFromBig(v *big.Rat) *Rat {
	if v == nil {
		return NewRat(0, 1)
	}
	return &Rat{V: new(big.Rat).Set(v)}
}

// NewRatFromInts constructs a canonical Rat p/q from arbitrary-precision Ints.
func NewRatFromInts(p, q *Int) (*Rat, error) {
	qv := q.bigVal()
	if qv.Sign() == 0 {
		return nil, errDivByZero
	}
	return &Rat{V: new(big.Rat).SetFrac(p.bigVal(), qv)}, nil
}

// RatFromString parses an exact rational from integer, fraction ("p/q"), decimal ("0.1"),
// or scientific notation ("1.5e-3").
func RatFromString(s string) (*Rat, error) {
	cleaned := stripSpacesAndUnderscores(s)
	if cleaned == "" {
		return nil, fmt.Errorf("%w: %q", errInvalidRat, s)
	}
	slash := -1
	for i := 0; i < len(cleaned); i++ {
		if cleaned[i] == '/' {
			if slash != -1 {
				return nil, fmt.Errorf("%w: %q", errInvalidRat, s)
			}
			slash = i
		}
	}
	if slash != -1 {
		numStr := cleaned[:slash]
		denStr := cleaned[slash+1:]
		n, err := IntFromString(numStr)
		if err != nil {
			return nil, fmt.Errorf("%w: %q", errInvalidRat, s)
		}
		d, err := IntFromString(denStr)
		if err != nil {
			return nil, fmt.Errorf("%w: %q", errInvalidRat, s)
		}
		if d.IsZero() {
			return nil, errDivByZero
		}
		return NewRatFromInts(n, d)
	}
	return ParseDec(cleaned)
}

// FromString parses s into a canonical Rat.
func (*Rat) FromString(s string) (*Rat, error) {
	return RatFromString(s)
}

// ParseDec parses an exact decimal or scientific-notation literal into a canonical Rat.
// Example: "0.1" -> 1/10, "1e-5" -> 1/100000, "-2.5E+3" -> -2500.
func ParseDec(s string) (*Rat, error) {
	cleaned := stripSpacesAndUnderscores(s)
	if cleaned == "" {
		return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
	}
	i := 0
	neg := false
	if cleaned[i] == '+' || cleaned[i] == '-' {
		neg = cleaned[i] == '-'
		i++
	}
	if i >= len(cleaned) {
		return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
	}
	digits := make([]byte, 0, len(cleaned))
	seenDot := false
	fracDigits := int64(0)
	for i < len(cleaned) {
		c := cleaned[i]
		if c >= '0' && c <= '9' {
			digits = append(digits, c)
			if seenDot {
				fracDigits++
			}
			i++
		} else if c == '.' && !seenDot {
			seenDot = true
			i++
		} else if c == 'e' || c == 'E' {
			break
		} else {
			return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
		}
	}
	if len(digits) == 0 {
		return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
	}
	var exp int64
	if i < len(cleaned) && (cleaned[i] == 'e' || cleaned[i] == 'E') {
		i++
		if i >= len(cleaned) {
			return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
		}
		eVal, err := strconv.ParseInt(cleaned[i:], 10, 64)
		if err != nil {
			return nil, fmt.Errorf("%w: exponent in %q", errInvalidDec, s)
		}
		exp = eVal
	}
	// Value = mant * 10^(exp - fracDigits)
	mant, ok := new(big.Int).SetString(string(digits), 10)
	if !ok {
		return nil, fmt.Errorf("%w: %q", errInvalidDec, s)
	}
	if neg {
		mant.Neg(mant)
	}
	if mant.Sign() == 0 {
		return NewRat(0, 1), nil
	}
	pow10 := new(big.Int).Sub(big.NewInt(exp), big.NewInt(fracDigits))
	if pow10.Cmp(big.NewInt(maxDecPow10)) > 0 || pow10.Cmp(big.NewInt(-maxDecPow10)) < 0 {
		return nil, fmt.Errorf("%w: decimal exponent %s exceeds %d", errExpLimit, pow10.String(), maxDecPow10)
	}
	ten := big.NewInt(10)
	if pow10.Sign() >= 0 {
		scale := new(big.Int).Exp(ten, pow10, nil)
		mant.Mul(mant, scale)
		return &Rat{V: new(big.Rat).SetInt(mant)}, nil
	}
	scale := new(big.Int).Exp(ten, new(big.Int).Abs(pow10), nil)
	return &Rat{V: new(big.Rat).SetFrac(mant, scale)}, nil
}

// FromFloat64Exact converts a finite IEEE-754 float64 to its exact dyadic Rat.
func FromFloat64Exact(f float64) (*Rat, error) {
	if math.IsNaN(f) || math.IsInf(f, 0) {
		return nil, fmt.Errorf("%w: %v", errNonFiniteF, f)
	}
	r := new(big.Rat).SetFloat64(f)
	if r == nil {
		return nil, fmt.Errorf("%w: %v", errNonFiniteF, f)
	}
	return &Rat{V: r}, nil
}

// FromFloat64Exact method wrapper matching Rat contract.
func (*Rat) FromFloat64Exact(f float64) (*Rat, error) {
	return FromFloat64Exact(f)
}

// ToBigRat returns a defensive copy of the underlying *big.Rat.
func (a *Rat) ToBigRat() *big.Rat {
	return new(big.Rat).Set(a.bigVal())
}

// Add returns a + b.
func (a *Rat) Add(b *Rat) *Rat {
	return &Rat{V: new(big.Rat).Add(a.bigVal(), b.bigVal())}
}

// Sub returns a - b.
func (a *Rat) Sub(b *Rat) *Rat {
	return &Rat{V: new(big.Rat).Sub(a.bigVal(), b.bigVal())}
}

// Mul returns a * b.
func (a *Rat) Mul(b *Rat) *Rat {
	return &Rat{V: new(big.Rat).Mul(a.bigVal(), b.bigVal())}
}

// Quo returns a / b, returning an error if b == 0.
func (a *Rat) Quo(b *Rat) (*Rat, error) {
	bv := b.bigVal()
	if bv.Sign() == 0 {
		return nil, errDivByZero
	}
	return &Rat{V: new(big.Rat).Quo(a.bigVal(), bv)}, nil
}

// PowInt returns a^n (0^0 == 1; negative n requires a != 0).
func (a *Rat) PowInt(n int64) (*Rat, error) {
	if n == 0 {
		return NewRat(1, 1), nil
	}
	av := a.bigVal()
	if av.Sign() == 0 {
		if n < 0 {
			return nil, errDivByZero
		}
		return NewRat(0, 1), nil
	}
	num, den := av.Num(), av.Denom()
	if den.Cmp(bigOne) == 0 {
		if num.Cmp(bigOne) == 0 {
			return NewRat(1, 1), nil
		}
		if num.Cmp(bigNegOne) == 0 {
			if n&1 == 0 {
				return NewRat(1, 1), nil
			}
			return NewRat(-1, 1), nil
		}
	}
	if n > maxPowExp || n < -maxPowExp {
		return nil, fmt.Errorf("%w: %d exceeds %d", errExpLimit, n, maxPowExp)
	}
	absN := n
	if absN < 0 {
		absN = -absN
	}
	if num.BitLen() > 1 && int64(num.BitLen()-1) > maxPowBits/absN {
		return nil, fmt.Errorf("%w: numerator bit length exceeds %d", errExpLimit, maxPowBits)
	}
	if den.BitLen() > 1 && int64(den.BitLen()-1) > maxPowBits/absN {
		return nil, fmt.Errorf("%w: denominator bit length exceeds %d", errExpLimit, maxPowBits)
	}
	bigN := big.NewInt(absN)
	if n < 0 {
		resNum := new(big.Int).Exp(den, bigN, nil)
		resDen := new(big.Int).Exp(num, bigN, nil)
		return &Rat{V: new(big.Rat).SetFrac(resNum, resDen)}, nil
	}
	resNum := new(big.Int).Exp(num, bigN, nil)
	resDen := new(big.Int).Exp(den, bigN, nil)
	return &Rat{V: new(big.Rat).SetFrac(resNum, resDen)}, nil
}

// Neg returns -a.
func (a *Rat) Neg() *Rat {
	return &Rat{V: new(big.Rat).Neg(a.bigVal())}
}

// Abs returns |a|.
func (a *Rat) Abs() *Rat {
	return &Rat{V: new(big.Rat).Abs(a.bigVal())}
}

// Cmp returns -1 if a < b, 0 if a == b, +1 if a > b.
func (a *Rat) Cmp(b *Rat) int {
	return a.bigVal().Cmp(b.bigVal())
}

// Equal reports whether a == b.
func (a *Rat) Equal(b *Rat) bool {
	return a.bigVal().Cmp(b.bigVal()) == 0
}

// Sign returns -1, 0, or +1.
func (a *Rat) Sign() int {
	return a.bigVal().Sign()
}

// IsZero reports whether a == 0.
func (a *Rat) IsZero() bool {
	return a.bigVal().Sign() == 0
}

// Num returns a copy of the canonical numerator.
func (a *Rat) Num() *Int {
	return &Int{V: new(big.Int).Set(a.bigVal().Num())}
}

// Den returns a copy of the canonical positive denominator.
func (a *Rat) Den() *Int {
	return &Int{V: new(big.Int).Set(a.bigVal().Denom())}
}

// Floor returns the greatest Int <= a.
func (a *Rat) Floor() *Int {
	av := a.bigVal()
	q, r := new(big.Int).QuoRem(av.Num(), av.Denom(), new(big.Int))
	if r.Sign() < 0 {
		q.Sub(q, bigOne)
	}
	return &Int{V: q}
}

// Ceil returns the least Int >= a.
func (a *Rat) Ceil() *Int {
	av := a.bigVal()
	q, r := new(big.Int).QuoRem(av.Num(), av.Denom(), new(big.Int))
	if r.Sign() > 0 {
		q.Add(q, bigOne)
	}
	return &Int{V: q}
}

// Float64 returns the nearest float64 and whether the conversion is exact.
func (a *Rat) Float64() (float64, bool) {
	return a.bigVal().Float64()
}

func stripSpacesAndUnderscores(s string) string {
	out := make([]byte, 0, len(s))
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '_' {
			continue
		}
		out = append(out, c)
	}
	return string(out)
}

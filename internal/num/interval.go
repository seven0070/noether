package num

import (
	"errors"
	"fmt"
	"math"
	"math/big"
)

const (
	// DefaultPrec is the default certified interval bit precision.
	DefaultPrec uint = 128
	// MinPrec is the minimum permitted interval bit precision.
	MinPrec uint = 53
)

var (
	errInvalidInterval = errors.New("num: invalid interval (lo > hi)")
	errIntervalDivZero = errors.New("num: interval division by interval containing zero")
	errIntervalDomain  = errors.New("num: interval domain error")
	errNaNFloat        = errors.New("num: float64 is NaN")
)

func normPrec(prec uint) uint {
	if prec == 0 {
		return DefaultPrec
	}
	if prec < MinPrec {
		return MinPrec
	}
	return prec
}

func maxPrec(a, b uint) uint {
	pa := normPrec(a)
	pb := normPrec(b)
	if pa >= pb {
		return pa
	}
	return pb
}

func newLo(prec uint) *big.Float {
	return new(big.Float).SetPrec(normPrec(prec)).SetMode(big.ToNegativeInf)
}

func newHi(prec uint) *big.Float {
	return new(big.Float).SetPrec(normPrec(prec)).SetMode(big.ToPositiveInf)
}

func makeInterval(lo, hi *big.Float, prec uint) *Interval {
	p := normPrec(prec)
	l := newLo(p).Set(lo)
	h := newHi(p).Set(hi)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

func newUnboundedInterval(prec uint) *Interval {
	p := normPrec(prec)
	l := newLo(p).SetInf(false)
	h := newHi(p).SetInf(true)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// NewInterval constructs an outward-rounded closed interval [lo, hi] at prec >= 53 (default 128).
func NewInterval(lo, hi *big.Float, prec uint) (*Interval, error) {
	if lo == nil || hi == nil {
		return nil, errInvalidInterval
	}
	p := normPrec(prec)
	l := newLo(p).Set(lo)
	h := newHi(p).Set(hi)
	if l.Cmp(h) > 0 {
		return nil, fmt.Errorf("%w: [%s, %s]", errInvalidInterval, l.Text('g', 18), h.Text('g', 18))
	}
	return &Interval{Lo: l, Hi: h, Prec: p}, nil
}

// NewIntervalFromInt returns an outward-rounded enclosure of exact integer n.
func NewIntervalFromInt(n *Int, prec uint) *Interval {
	p := normPrec(prec)
	nv := n.bigVal()
	l := newLo(p).SetInt(nv)
	h := newHi(p).SetInt(nv)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// NewIntervalFromRat returns an outward-rounded enclosure of exact rational r.
func NewIntervalFromRat(r *Rat, prec uint) *Interval {
	return NewIntervalFromBigRat(r.bigVal(), prec)
}

// NewIntervalFromBigRat returns an outward-rounded enclosure of exact *big.Rat r.
func NewIntervalFromBigRat(r *big.Rat, prec uint) *Interval {
	p := normPrec(prec)
	if r == nil {
		r = new(big.Rat)
	}
	l := newLo(p).SetRat(r)
	h := newHi(p).SetRat(r)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// NewIntervalFromEndpoints constructs an outward-rounded enclosure of [lo, hi] from exact *big.Rat endpoints.
func NewIntervalFromEndpoints(lo, hi *big.Rat, prec uint) (*Interval, error) {
	if lo == nil || hi == nil || lo.Cmp(hi) > 0 {
		return nil, errInvalidInterval
	}
	p := normPrec(prec)
	l := newLo(p).SetRat(lo)
	h := newHi(p).SetRat(hi)
	return &Interval{Lo: l, Hi: h, Prec: p}, nil
}

// NewIntervalFromFloatExact returns an outward-rounded point enclosure of IEEE-754 float64 f.
// Rejects NaN.
func NewIntervalFromFloatExact(f float64, prec uint) (*Interval, error) {
	if math.IsNaN(f) {
		return nil, errNaNFloat
	}
	p := normPrec(prec)
	l := newLo(p).SetFloat64(f)
	h := newHi(p).SetFloat64(f)
	return &Interval{Lo: l, Hi: h, Prec: p}, nil
}

// NewIntervalULP returns the outward-rounded enclosure [next_down(f), next_up(f)] for IEEE-754 f.
// Rejects NaN.
func NewIntervalULP(f float64, prec uint) (*Interval, error) {
	if math.IsNaN(f) {
		return nil, errNaNFloat
	}
	p := normPrec(prec)
	loF := math.Nextafter(f, math.Inf(-1))
	hiF := math.Nextafter(f, math.Inf(1))
	l := newLo(p).SetFloat64(loF)
	h := newHi(p).SetFloat64(hiF)
	return &Interval{Lo: l, Hi: h, Prec: p}, nil
}

// String formats iv as "[lo, hi]".
func (iv *Interval) String() string {
	if iv == nil || iv.Lo == nil || iv.Hi == nil {
		return "[0, 0]"
	}
	return fmt.Sprintf("[%s, %s]", iv.Lo.Text('g', 20), iv.Hi.Text('g', 20))
}

func (iv *Interval) ensure() *Interval {
	if iv == nil || iv.Lo == nil || iv.Hi == nil {
		return NewIntervalFromInt(NewInt(0), DefaultPrec)
	}
	return iv
}

// Clone returns a deep copy of iv normalized to prec >= MinPrec.
func (iv *Interval) Clone() *Interval {
	a := iv.ensure()
	p := normPrec(a.Prec)
	return makeInterval(a.Lo, a.Hi, p)
}

// RoundTo rounds iv outward to the given precision (clamped >= MinPrec).
func (iv *Interval) RoundTo(prec uint) *Interval {
	a := iv.ensure()
	return makeInterval(a.Lo, a.Hi, prec)
}

// Neg returns -iv = [-hi, -lo] with outward rounding.
func (iv *Interval) Neg() *Interval {
	a := iv.ensure()
	p := normPrec(a.Prec)
	l := newLo(p).Neg(a.Hi)
	h := newHi(p).Neg(a.Lo)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// Abs returns the tight outward-rounded enclosure of {|x| : x in iv}.
func (iv *Interval) Abs() *Interval {
	a := iv.ensure()
	p := normPrec(a.Prec)
	if a.Lo.Sign() >= 0 {
		return makeInterval(a.Lo, a.Hi, p)
	}
	if a.Hi.Sign() <= 0 {
		return a.Neg()
	}
	negLo := newHi(p).Neg(a.Lo)
	hi := newHi(p).Set(a.Hi)
	if negLo.Cmp(hi) > 0 {
		hi = negLo
	}
	return &Interval{Lo: newLo(p).SetFloat64(0), Hi: hi, Prec: p}
}

// Add returns the outward-rounded interval sum a + b.
func (a *Interval) Add(b *Interval) *Interval {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	l := newLo(p).Add(x.Lo, y.Lo)
	h := newHi(p).Add(x.Hi, y.Hi)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// Sub returns the outward-rounded interval difference a - b.
func (a *Interval) Sub(b *Interval) *Interval {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	l := newLo(p).Sub(x.Lo, y.Hi)
	h := newHi(p).Sub(x.Hi, y.Lo)
	return &Interval{Lo: l, Hi: h, Prec: p}
}

// mulBounded computes x * y with explicit rounding mode, returning [-Inf,+Inf] on 0*Inf.
func mulEndpoint(out, x, y *big.Float) bool {
	if (x.Sign() == 0 && y.IsInf()) || (y.Sign() == 0 && x.IsInf()) {
		return false
	}
	out.Mul(x, y)
	return true
}

// Mul returns the outward-rounded interval product a * b.
func (a *Interval) Mul(b *Interval) *Interval {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	pairs := [4][2]*big.Float{
		{x.Lo, y.Lo},
		{x.Lo, y.Hi},
		{x.Hi, y.Lo},
		{x.Hi, y.Hi},
	}
	var lo, hi *big.Float
	for _, pr := range pairs {
		cl := newLo(p)
		ch := newHi(p)
		if !mulEndpoint(cl, pr[0], pr[1]) || !mulEndpoint(ch, pr[0], pr[1]) {
			return newUnboundedInterval(p)
		}
		if lo == nil || cl.Cmp(lo) < 0 {
			lo = cl
		}
		if hi == nil || ch.Cmp(hi) > 0 {
			hi = ch
		}
	}
	return &Interval{Lo: lo, Hi: hi, Prec: p}
}

// Div returns the outward-rounded interval quotient a / b.
// Returns an error if b contains zero.
func (a *Interval) Div(b *Interval) (*Interval, error) {
	x, y := a.ensure(), b.ensure()
	if y.ContainsZero() {
		return nil, fmt.Errorf("%w: %s / %s", errIntervalDivZero, x.String(), y.String())
	}
	p := maxPrec(x.Prec, y.Prec)
	pairs := [4][2]*big.Float{
		{x.Lo, y.Lo},
		{x.Lo, y.Hi},
		{x.Hi, y.Lo},
		{x.Hi, y.Hi},
	}
	var lo, hi *big.Float
	for _, pr := range pairs {
		cl := newLo(p).Quo(pr[0], pr[1])
		ch := newHi(p).Quo(pr[0], pr[1])
		if lo == nil || cl.Cmp(lo) < 0 {
			lo = cl
		}
		if hi == nil || ch.Cmp(hi) > 0 {
			hi = ch
		}
	}
	return &Interval{Lo: lo, Hi: hi, Prec: p}, nil
}

// DivExtended performs Kahan extended interval division a / b, returning 0, 1, or 2 closed intervals.
// Used by Interval Newton when the derivative enclosure contains zero.
func (a *Interval) DivExtended(b *Interval) []*Interval {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	if !y.ContainsZero() {
		iv, err := x.Div(y)
		if err != nil {
			return []*Interval{newUnboundedInterval(p)}
		}
		return []*Interval{iv}
	}
	// If 0 is in numerator and denominator, any real value is possible.
	if x.ContainsZero() {
		return []*Interval{newUnboundedInterval(p)}
	}
	yLoZero := y.Lo.Sign() == 0
	yHiZero := y.Hi.Sign() == 0
	if yLoZero && yHiZero {
		// Non-zero divided by [0, 0]: empty set.
		return nil
	}
	negInf := func() *big.Float { return newLo(p).SetInf(true) }
	posInf := func() *big.Float { return newHi(p).SetInf(false) }

	if yLoZero { // y = [0, hi] with hi > 0
		if x.Hi.Sign() < 0 {
			return []*Interval{{Lo: negInf(), Hi: newHi(p).Quo(x.Hi, y.Hi), Prec: p}}
		}
		return []*Interval{{Lo: newLo(p).Quo(x.Lo, y.Hi), Hi: posInf(), Prec: p}}
	}
	if yHiZero { // y = [lo, 0] with lo < 0
		if x.Hi.Sign() < 0 {
			return []*Interval{{Lo: newLo(p).Quo(x.Hi, y.Lo), Hi: posInf(), Prec: p}}
		}
		return []*Interval{{Lo: negInf(), Hi: newHi(p).Quo(x.Lo, y.Lo), Prec: p}}
	}
	// y = [lo, hi] with lo < 0 < hi
	if x.Hi.Sign() < 0 {
		left := &Interval{Lo: negInf(), Hi: newHi(p).Quo(x.Hi, y.Hi), Prec: p}
		right := &Interval{Lo: newLo(p).Quo(x.Hi, y.Lo), Hi: posInf(), Prec: p}
		return []*Interval{left, right}
	}
	// x.Lo > 0
	left := &Interval{Lo: negInf(), Hi: newHi(p).Quo(x.Lo, y.Lo), Prec: p}
	right := &Interval{Lo: newLo(p).Quo(x.Lo, y.Hi), Hi: posInf(), Prec: p}
	return []*Interval{left, right}
}

// Sqrt returns the outward-rounded square root enclosure of iv.
// Errors if iv.Hi < 0; if iv.Lo < 0 <= iv.Hi, clamps lower bound to 0 (real domain).
func (iv *Interval) Sqrt() (*Interval, error) {
	a := iv.ensure()
	p := normPrec(a.Prec)
	if a.Hi.Sign() < 0 {
		return nil, fmt.Errorf("%w: sqrt of negative interval %s", errIntervalDomain, a.String())
	}
	loIn := newLo(p).Set(a.Lo)
	if loIn.Sign() < 0 {
		loIn.SetFloat64(0)
	}
	l := newLo(p).Sqrt(loIn)
	h := newHi(p).Sqrt(a.Hi)
	return &Interval{Lo: l, Hi: h, Prec: p}, nil
}

// powEndpoint computes v^n (n > 0, v >= 0) with the specified rounding mode.
func powNonNegInt(v *big.Float, n uint64, p uint, mode big.RoundingMode) *big.Float {
	res := new(big.Float).SetPrec(p).SetMode(mode).SetFloat64(1)
	base := new(big.Float).SetPrec(p).SetMode(mode).Set(v)
	for n > 0 {
		if n&1 == 1 {
			res.Mul(res, base)
		}
		n >>= 1
		if n > 0 {
			base.Mul(base, base)
		}
	}
	return res
}

// PowInt returns the tight outward-rounded enclosure of iv^n for integer n.
func (iv *Interval) PowInt(n int64) (*Interval, error) {
	a := iv.ensure()
	p := normPrec(a.Prec)
	if n == 0 {
		return NewIntervalFromInt(NewInt(1), p), nil
	}
	if n == 1 {
		return a.Clone(), nil
	}
	if n < 0 {
		if a.ContainsZero() {
			return nil, fmt.Errorf("%w: %s^%d", errIntervalDivZero, a.String(), n)
		}
		var absN uint64
		if n == math.MinInt64 {
			absN = 1 << 63
		} else {
			absN = uint64(-n)
		}
		pos, err := a.powPosUint(absN, p)
		if err != nil {
			return nil, err
		}
		return NewIntervalFromInt(NewInt(1), p).Div(pos)
	}
	return a.powPosUint(uint64(n), p)
}

func (a *Interval) powPosUint(n uint64, p uint) (*Interval, error) {
	if n%2 == 1 {
		// Strictly increasing on all of R.
		l := powOddInt(a.Lo, n, p, big.ToNegativeInf)
		h := powOddInt(a.Hi, n, p, big.ToPositiveInf)
		return &Interval{Lo: l, Hi: h, Prec: p}, nil
	}
	// Even exponent.
	if a.Lo.Sign() >= 0 {
		l := powNonNegInt(a.Lo, n, p, big.ToNegativeInf)
		h := powNonNegInt(a.Hi, n, p, big.ToPositiveInf)
		return &Interval{Lo: l, Hi: h, Prec: p}, nil
	}
	if a.Hi.Sign() <= 0 {
		negHi := newLo(p).Neg(a.Hi)
		negLo := newHi(p).Neg(a.Lo)
		l := powNonNegInt(negHi, n, p, big.ToNegativeInf)
		h := powNonNegInt(negLo, n, p, big.ToPositiveInf)
		return &Interval{Lo: l, Hi: h, Prec: p}, nil
	}
	// 0 in [Lo, Hi].
	absLo := newHi(p).Neg(a.Lo)
	maxAbs := newHi(p).Set(a.Hi)
	if absLo.Cmp(maxAbs) > 0 {
		maxAbs = absLo
	}
	return &Interval{
		Lo:   newLo(p).SetFloat64(0),
		Hi:   powNonNegInt(maxAbs, n, p, big.ToPositiveInf),
		Prec: p,
	}, nil
}

func powOddInt(v *big.Float, n uint64, p uint, mode big.RoundingMode) *big.Float {
	if v.Sign() >= 0 {
		return powNonNegInt(v, n, p, mode)
	}
	// (-|v|)^n = -(|v|^n); flip rounding mode when negating.
	invMode := big.ToPositiveInf
	if mode == big.ToPositiveInf {
		invMode = big.ToNegativeInf
	}
	absV := new(big.Float).SetPrec(p).SetMode(invMode).Neg(v)
	mag := powNonNegInt(absV, n, p, invMode)
	return new(big.Float).SetPrec(p).SetMode(mode).Neg(mag)
}

// PowRat raises iv to exact rational exponent r.
func (iv *Interval) PowRat(r *Rat) (*Interval, error) {
	a := iv.ensure()
	p := normPrec(a.Prec)
	rv := r.bigVal()
	if rv.IsInt() && rv.Num().IsInt64() {
		return a.PowInt(rv.Num().Int64())
	}
	return a.Pow(NewIntervalFromBigRat(rv, p))
}

// Pow raises iv to interval exponent b.
// Handles point-integer exponents on any real base; otherwise requires iv.Lo > 0
// (or iv.Lo == 0 with b.Lo > 0).
func (iv *Interval) Pow(b *Interval) (*Interval, error) {
	a := iv.ensure()
	e := b.ensure()
	p := maxPrec(a.Prec, e.Prec)
	// Fast exact integer exponent path (supports negative bases).
	if e.Lo.Cmp(e.Hi) == 0 && e.Lo.IsInt() {
		ei, acc := e.Lo.Int64()
		if acc == big.Exact {
			return a.PowInt(ei)
		}
	}
	if a.Lo.Sign() < 0 {
		return nil, fmt.Errorf("%w: non-integer power of negative interval %s^%s", errIntervalDomain, a.String(), e.String())
	}
	if a.Lo.Sign() == 0 {
		if e.Lo.Sign() <= 0 {
			return nil, fmt.Errorf("%w: non-positive power of interval containing 0: %s^%s", errIntervalDomain, a.String(), e.String())
		}
		if a.Hi.Sign() == 0 {
			return NewIntervalFromInt(NewInt(0), p), nil
		}
		hiOnly := makeInterval(a.Hi, a.Hi, p)
		lnHi, err := IVLn(hiOnly)
		if err != nil {
			return nil, err
		}
		expHi, err := IVExp(e.Mul(lnHi))
		if err != nil {
			return nil, err
		}
		return &Interval{Lo: newLo(p).SetFloat64(0), Hi: newHi(p).Set(expHi.Hi), Prec: p}, nil
	}
	lnA, err := IVLn(a.RoundTo(p))
	if err != nil {
		return nil, err
	}
	return IVExp(e.RoundTo(p).Mul(lnA))
}

// Intersect returns the intersection of a and b, or (nil, false) if disjoint.
func (a *Interval) Intersect(b *Interval) (*Interval, bool) {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	lo := x.Lo
	if y.Lo.Cmp(lo) > 0 {
		lo = y.Lo
	}
	hi := x.Hi
	if y.Hi.Cmp(hi) < 0 {
		hi = y.Hi
	}
	if lo.Cmp(hi) > 0 {
		return nil, false
	}
	return makeInterval(lo, hi, p), true
}

// Hull returns the smallest closed interval containing both a and b.
func (a *Interval) Hull(b *Interval) *Interval {
	x, y := a.ensure(), b.ensure()
	p := maxPrec(x.Prec, y.Prec)
	lo := x.Lo
	if y.Lo.Cmp(lo) < 0 {
		lo = y.Lo
	}
	hi := x.Hi
	if y.Hi.Cmp(hi) > 0 {
		hi = y.Hi
	}
	return makeInterval(lo, hi, p)
}

// Midpoint returns (Lo + Hi) / 2 at precision iv.Prec.
func (iv *Interval) Midpoint() *big.Float {
	a := iv.ensure()
	p := normPrec(a.Prec)
	if a.Lo.IsInf() && a.Hi.IsInf() {
		return new(big.Float).SetPrec(p).SetFloat64(0)
	}
	if a.Lo.IsInf() {
		return new(big.Float).SetPrec(p).Set(a.Hi)
	}
	if a.Hi.IsInf() {
		return new(big.Float).SetPrec(p).Set(a.Lo)
	}
	sum := new(big.Float).SetPrec(p).Add(a.Lo, a.Hi)
	return sum.Quo(sum, new(big.Float).SetPrec(p).SetFloat64(2))
}

// MidpointInterval returns a tight outward-rounded enclosure of the midpoint (Lo+Hi)/2.
func (iv *Interval) MidpointInterval() *Interval {
	a := iv.ensure()
	p := normPrec(a.Prec)
	if !a.IsFinite() {
		m := a.Midpoint()
		return makeInterval(m, m, p)
	}
	two := new(big.Float).SetPrec(p).SetFloat64(2)
	lo := newLo(p).Add(a.Lo, a.Hi)
	lo.Quo(lo, two)
	hi := newHi(p).Add(a.Lo, a.Hi)
	hi.Quo(hi, two)
	// Clamp inside [a.Lo, a.Hi] if rounding drifted on ultra-narrow intervals.
	if lo.Cmp(a.Lo) < 0 {
		lo.Set(a.Lo)
	}
	if hi.Cmp(a.Hi) > 0 {
		hi.Set(a.Hi)
	}
	return &Interval{Lo: lo, Hi: hi, Prec: p}
}

// WidthBig returns the upper-rounded width Hi - Lo as *big.Float.
func (iv *Interval) WidthBig() *big.Float {
	a := iv.ensure()
	p := normPrec(a.Prec)
	return newHi(p).Sub(a.Hi, a.Lo)
}

// Width returns an upper-rounded float64 width (never underestimates true width).
func (iv *Interval) Width() float64 {
	w := iv.WidthBig()
	wf := new(big.Float).SetPrec(MinPrec).SetMode(big.ToPositiveInf).Set(w)
	f, _ := wf.Float64()
	return f
}

// LoFloat returns Lo rounded toward -infinity as float64.
func (iv *Interval) LoFloat() float64 {
	a := iv.ensure()
	f := new(big.Float).SetPrec(MinPrec).SetMode(big.ToNegativeInf).Set(a.Lo)
	v, _ := f.Float64()
	return v
}

// HiFloat returns Hi rounded toward +infinity as float64.
func (iv *Interval) HiFloat() float64 {
	a := iv.ensure()
	f := new(big.Float).SetPrec(MinPrec).SetMode(big.ToPositiveInf).Set(a.Hi)
	v, _ := f.Float64()
	return v
}

// IsFinite reports whether both endpoints are finite.
func (iv *Interval) IsFinite() bool {
	a := iv.ensure()
	return !a.Lo.IsInf() && !a.Hi.IsInf()
}

// Contains reports whether Lo <= x <= Hi.
func (iv *Interval) Contains(x *big.Float) bool {
	a := iv.ensure()
	if x == nil {
		return false
	}
	return a.Lo.Cmp(x) <= 0 && x.Cmp(a.Hi) <= 0
}

// ContainsRat reports whether Lo <= r <= Hi using exact rational comparison.
func (iv *Interval) ContainsRat(r *Rat) bool {
	return iv.ContainsBigRat(r.bigVal())
}

// ContainsBigRat reports whether Lo <= r <= Hi using exact rational comparison.
func (iv *Interval) ContainsBigRat(r *big.Rat) bool {
	a := iv.ensure()
	if r == nil {
		return false
	}
	if !a.Lo.IsInf() {
		loR, _ := a.Lo.Rat(nil)
		if loR.Cmp(r) > 0 {
			return false
		}
	} else if a.Lo.Sign() > 0 {
		return false
	}
	if !a.Hi.IsInf() {
		hiR, _ := a.Hi.Rat(nil)
		if r.Cmp(hiR) > 0 {
			return false
		}
	} else if a.Hi.Sign() < 0 {
		return false
	}
	return true
}

// ContainsZero reports whether 0 lies in [Lo, Hi].
func (iv *Interval) ContainsZero() bool {
	a := iv.ensure()
	return a.Lo.Sign() <= 0 && a.Hi.Sign() >= 0
}

// IsSubset reports whether a is a subset of b (b.Lo <= a.Lo && a.Hi <= b.Hi).
func (a *Interval) IsSubset(b *Interval) bool {
	x, y := a.ensure(), b.ensure()
	return y.Lo.Cmp(x.Lo) <= 0 && x.Hi.Cmp(y.Hi) <= 0
}

// IsStrictSubset reports whether a lies strictly in the interior of b (b.Lo < a.Lo && a.Hi < b.Hi).
func (a *Interval) IsStrictSubset(b *Interval) bool {
	x, y := a.ensure(), b.ensure()
	return y.Lo.Cmp(x.Lo) < 0 && x.Hi.Cmp(y.Hi) < 0
}

// Kleene 3-valued logic comparisons.

// CmpEq returns TriTrue iff both are identical point intervals, TriFalse if disjoint, else TriUnknown.
func (a *Interval) CmpEq(b *Interval) TriBool {
	x, y := a.ensure(), b.ensure()
	if x.IsFinite() && y.IsFinite() &&
		x.Lo.Cmp(x.Hi) == 0 && y.Lo.Cmp(y.Hi) == 0 && x.Lo.Cmp(y.Lo) == 0 {
		return TriTrue
	}
	if x.Hi.Cmp(y.Lo) < 0 || y.Hi.Cmp(x.Lo) < 0 {
		return TriFalse
	}
	return TriUnknown
}

// CmpLt returns TriTrue iff all x in a, y in b satisfy x < y; TriFalse iff all satisfy x >= y; else TriUnknown.
func (a *Interval) CmpLt(b *Interval) TriBool {
	x, y := a.ensure(), b.ensure()
	if x.Hi.Cmp(y.Lo) < 0 {
		return TriTrue
	}
	if x.Lo.Cmp(y.Hi) >= 0 {
		return TriFalse
	}
	return TriUnknown
}

// CmpLe returns TriTrue iff all x in a, y in b satisfy x <= y; TriFalse iff all satisfy x > y; else TriUnknown.
func (a *Interval) CmpLe(b *Interval) TriBool {
	x, y := a.ensure(), b.ensure()
	if x.Hi.Cmp(y.Lo) <= 0 {
		return TriTrue
	}
	if x.Lo.Cmp(y.Hi) > 0 {
		return TriFalse
	}
	return TriUnknown
}

// CmpGt returns b.CmpLt(a).
func (a *Interval) CmpGt(b *Interval) TriBool {
	return b.CmpLt(a)
}

// CmpGe returns b.CmpLe(a).
func (a *Interval) CmpGe(b *Interval) TriBool {
	return b.CmpLe(a)
}

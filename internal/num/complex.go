package num

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strconv"
)

// ComplexRat represents an exact rational complex number Re + Im*i.
// No silent coercions to ComplexIV or ComplexFloat are provided.
type ComplexRat struct {
	Re *Rat
	Im *Rat
}

// NewComplexRat constructs an exact rational complex number, treating nil components as 0.
func NewComplexRat(re, im *Rat) *ComplexRat {
	return &ComplexRat{
		Re: NewRatFromBig(re.bigVal()),
		Im: NewRatFromBig(im.bigVal()),
	}
}

func (a *ComplexRat) ensure() *ComplexRat {
	if a == nil {
		return NewComplexRat(nil, nil)
	}
	return &ComplexRat{
		Re: NewRatFromBig(a.Re.bigVal()),
		Im: NewRatFromBig(a.Im.bigVal()),
	}
}

// Add returns the exact sum a + b.
func (a *ComplexRat) Add(b *ComplexRat) *ComplexRat {
	x, y := a.ensure(), b.ensure()
	return &ComplexRat{Re: x.Re.Add(y.Re), Im: x.Im.Add(y.Im)}
}

// Sub returns the exact difference a - b.
func (a *ComplexRat) Sub(b *ComplexRat) *ComplexRat {
	x, y := a.ensure(), b.ensure()
	return &ComplexRat{Re: x.Re.Sub(y.Re), Im: x.Im.Sub(y.Im)}
}

// Neg returns -a.
func (a *ComplexRat) Neg() *ComplexRat {
	x := a.ensure()
	return &ComplexRat{Re: x.Re.Neg(), Im: x.Im.Neg()}
}

// Mul returns the exact product a * b.
func (a *ComplexRat) Mul(b *ComplexRat) *ComplexRat {
	x, y := a.ensure(), b.ensure()
	re := x.Re.Mul(y.Re).Sub(x.Im.Mul(y.Im))
	im := x.Re.Mul(y.Im).Add(x.Im.Mul(y.Re))
	return &ComplexRat{Re: re, Im: im}
}

// Div returns the exact quotient a / b, returning an error if b == 0.
func (a *ComplexRat) Div(b *ComplexRat) (*ComplexRat, error) {
	x, y := a.ensure(), b.ensure()
	denom := y.Abs2()
	if denom.IsZero() {
		return nil, errDivByZero
	}
	reNum := x.Re.Mul(y.Re).Add(x.Im.Mul(y.Im))
	imNum := x.Im.Mul(y.Re).Sub(x.Re.Mul(y.Im))
	re, err := reNum.Quo(denom)
	if err != nil {
		return nil, err
	}
	im, err := imNum.Quo(denom)
	if err != nil {
		return nil, err
	}
	return &ComplexRat{Re: re, Im: im}, nil
}

// Conj returns the complex conjugate a.Re - a.Im*i.
func (a *ComplexRat) Conj() *ComplexRat {
	x := a.ensure()
	return &ComplexRat{Re: x.Re, Im: x.Im.Neg()}
}

// Abs2 returns the exact squared modulus a.Re^2 + a.Im^2.
func (a *ComplexRat) Abs2() *Rat {
	x := a.ensure()
	return x.Re.Mul(x.Re).Add(x.Im.Mul(x.Im))
}

// PowInt returns the exact integer power a^n (0^0 == 1; negative n requires a != 0).
func (a *ComplexRat) PowInt(n int64) (*ComplexRat, error) {
	x := a.ensure()
	if n == 0 {
		return NewComplexRat(NewRat(1, 1), NewRat(0, 1)), nil
	}
	if n > maxPowExp || n < -maxPowExp {
		return nil, fmt.Errorf("%w: %d exceeds %d", errExpLimit, n, maxPowExp)
	}
	if n < 0 {
		if x.IsZero() {
			return nil, errDivByZero
		}
		var err error
		x, err = NewComplexRat(NewRat(1, 1), NewRat(0, 1)).Div(x)
		if err != nil {
			return nil, err
		}
		n = -n
	}
	if x.IsZero() {
		return NewComplexRat(NewRat(0, 1), NewRat(0, 1)), nil
	}
	res := NewComplexRat(NewRat(1, 1), NewRat(0, 1))
	base := x
	e := n
	for e > 0 {
		if e&1 == 1 {
			res = res.Mul(base)
		}
		e >>= 1
		if e > 0 {
			base = base.Mul(base)
		}
	}
	return res, nil
}

// Equal reports whether a == b exactly.
func (a *ComplexRat) Equal(b *ComplexRat) bool {
	x, y := a.ensure(), b.ensure()
	return x.Re.Equal(y.Re) && x.Im.Equal(y.Im)
}

// IsZero reports whether a == 0 + 0i exactly.
func (a *ComplexRat) IsZero() bool {
	x := a.ensure()
	return x.Re.IsZero() && x.Im.IsZero()
}

// String formats a as a canonical rational complex string.
func (a *ComplexRat) String() string {
	x := a.ensure()
	if x.Im.IsZero() {
		return x.Re.String()
	}
	if x.Re.IsZero() {
		return x.Im.String() + "i"
	}
	if x.Im.Sign() > 0 {
		return x.Re.String() + "+" + x.Im.String() + "i"
	}
	return x.Re.String() + x.Im.String() + "i"
}

// ComplexIV represents a certified outward-rounded complex interval rectangle [Re] + [Im]*i.
// No silent coercions to ComplexRat or ComplexFloat are provided.
type ComplexIV struct {
	Re *Interval
	Im *Interval
}

// NewComplexIV constructs a ComplexIV from clones of re and im, treating nil components as [0, 0].
func NewComplexIV(re, im *Interval) *ComplexIV {
	var p uint = DefaultPrec
	if re != nil && im != nil {
		p = maxPrec(re.Prec, im.Prec)
	} else if re != nil {
		p = normPrec(re.Prec)
	} else if im != nil {
		p = normPrec(im.Prec)
	}
	var r, i *Interval
	if re != nil {
		r = re.Clone()
	} else {
		r = NewIntervalFromInt(NewInt(0), p)
	}
	if im != nil {
		i = im.Clone()
	} else {
		i = NewIntervalFromInt(NewInt(0), p)
	}
	return &ComplexIV{Re: r, Im: i}
}

func (a *ComplexIV) ensure() *ComplexIV {
	if a == nil {
		z := NewIntervalFromInt(NewInt(0), DefaultPrec)
		return &ComplexIV{Re: z, Im: z.Clone()}
	}
	return NewComplexIV(a.Re, a.Im)
}

func (a *ComplexIV) prec() uint {
	return maxPrec(a.Re.Prec, a.Im.Prec)
}

// Add returns the outward-rounded sum a + b.
func (a *ComplexIV) Add(b *ComplexIV) *ComplexIV {
	x, y := a.ensure(), b.ensure()
	return &ComplexIV{Re: x.Re.Add(y.Re), Im: x.Im.Add(y.Im)}
}

// Sub returns the outward-rounded difference a - b.
func (a *ComplexIV) Sub(b *ComplexIV) *ComplexIV {
	x, y := a.ensure(), b.ensure()
	return &ComplexIV{Re: x.Re.Sub(y.Re), Im: x.Im.Sub(y.Im)}
}

// Neg returns -a with outward rounding.
func (a *ComplexIV) Neg() *ComplexIV {
	x := a.ensure()
	return &ComplexIV{Re: x.Re.Neg(), Im: x.Im.Neg()}
}

// Mul returns the outward-rounded product a * b.
func (a *ComplexIV) Mul(b *ComplexIV) *ComplexIV {
	x, y := a.ensure(), b.ensure()
	re := x.Re.Mul(y.Re).Sub(x.Im.Mul(y.Im))
	im := x.Re.Mul(y.Im).Add(x.Im.Mul(y.Re))
	return &ComplexIV{Re: re, Im: im}
}

// squareIV computes a^2 using PowInt(2) on components for tighter bounds around zero.
func (a *ComplexIV) squareIV() *ComplexIV {
	x := a.ensure()
	re2, err := x.Re.PowInt(2)
	if err != nil {
		panic(err)
	}
	im2, err := x.Im.PowInt(2)
	if err != nil {
		panic(err)
	}
	two := NewIntervalFromInt(NewInt(2), x.prec())
	return &ComplexIV{
		Re: re2.Sub(im2),
		Im: two.Mul(x.Re).Mul(x.Im),
	}
}

// Div returns the outward-rounded quotient a / b.
// Returns an error if |b|^2 contains zero.
func (a *ComplexIV) Div(b *ComplexIV) (*ComplexIV, error) {
	x, y := a.ensure(), b.ensure()
	denom := y.Abs2()
	if denom.ContainsZero() {
		return nil, fmt.Errorf("%w: complex interval division by %s", errIntervalDivZero, y.String())
	}
	reNum := x.Re.Mul(y.Re).Add(x.Im.Mul(y.Im))
	imNum := x.Im.Mul(y.Re).Sub(x.Re.Mul(y.Im))
	re, err := reNum.Div(denom)
	if err != nil {
		return nil, err
	}
	im, err := imNum.Div(denom)
	if err != nil {
		return nil, err
	}
	return &ComplexIV{Re: re, Im: im}, nil
}

// Conj returns the outward-rounded complex conjugate a.Re - a.Im*i.
func (a *ComplexIV) Conj() *ComplexIV {
	x := a.ensure()
	return &ComplexIV{Re: x.Re, Im: x.Im.Neg()}
}

// Abs2 returns a tight outward-rounded enclosure of a.Re^2 + a.Im^2.
func (a *ComplexIV) Abs2() *Interval {
	x := a.ensure()
	re2, err := x.Re.PowInt(2)
	if err != nil {
		panic(err)
	}
	im2, err := x.Im.PowInt(2)
	if err != nil {
		panic(err)
	}
	return re2.Add(im2)
}

// Abs returns a certified outward-rounded enclosure of |a| = sqrt(a.Re^2 + a.Im^2).
func (a *ComplexIV) Abs() (*Interval, error) {
	return a.Abs2().Sqrt()
}

// Arg returns a certified outward-rounded enclosure of arg(a) = atan2(a.Im, a.Re) in [-pi, pi].
func (a *ComplexIV) Arg() (*Interval, error) {
	x := a.ensure()
	return IVAtan2(x.Im, x.Re)
}

// Exp returns a certified outward-rounded enclosure of exp(a) = exp(Re)*(cos(Im) + i*sin(Im)).
func (a *ComplexIV) Exp() (*ComplexIV, error) {
	x := a.ensure()
	ex, err := IVExp(x.Re)
	if err != nil {
		return nil, err
	}
	cy, err := IVCos(x.Im)
	if err != nil {
		return nil, err
	}
	sy, err := IVSin(x.Im)
	if err != nil {
		return nil, err
	}
	return &ComplexIV{Re: ex.Mul(cy), Im: ex.Mul(sy)}, nil
}

func hypotPointIV(x, y *big.Float, wp uint) *Interval {
	xIV := makeInterval(x, x, wp)
	yIV := makeInterval(y, y, wp)
	x2, err := xIV.PowInt(2)
	if err != nil {
		panic(err)
	}
	y2, err := yIV.PowInt(2)
	if err != nil {
		panic(err)
	}
	r, err := x2.Add(y2).Sqrt()
	if err != nil {
		panic(err)
	}
	return r
}

func sqrtPlusHalf(x, y *big.Float, wp uint) *Interval {
	// Computes sqrt((hypot(x, y) + x) / 2); cancellation-free when x >= 0.
	r := hypotPointIV(x, y, wp)
	xIV := makeInterval(x, x, wp)
	two := NewIntervalFromInt(NewInt(2), wp)
	q, err := r.Add(xIV).Div(two)
	if err != nil {
		panic(err)
	}
	if q.Lo.Sign() < 0 {
		q.Lo.SetFloat64(0)
	}
	res, err := q.Sqrt()
	if err != nil {
		panic(err)
	}
	return res
}

func sqrtMinusHalf(x, y *big.Float, wp uint) *Interval {
	// Computes sqrt((hypot(x, y) - x) / 2); cancellation-free when x <= 0.
	r := hypotPointIV(x, y, wp)
	xIV := makeInterval(x, x, wp)
	two := NewIntervalFromInt(NewInt(2), wp)
	q, err := r.Sub(xIV).Div(two)
	if err != nil {
		panic(err)
	}
	if q.Lo.Sign() < 0 {
		q.Lo.SetFloat64(0)
	}
	res, err := q.Sqrt()
	if err != nil {
		panic(err)
	}
	return res
}

// Sqrt returns a certified outward-rounded enclosure of the principal square root of a
// (with Re(sqrt(a)) >= 0 and branch cut along the negative real axis).
// Uses monotonicity and cancellation-free half-plane formulas across all quadrants.
func (a *ComplexIV) Sqrt() (*ComplexIV, error) {
	z := a.ensure()
	p := z.prec()
	if !z.Re.IsFinite() || !z.Im.IsFinite() {
		return nil, fmt.Errorf("%w: complex sqrt of non-finite interval %s", errIntervalDomain, z.String())
	}
	wp := p + 32
	x := z.Re.RoundTo(wp)
	y := z.Im.RoundTo(wp)
	two := NewIntervalFromInt(NewInt(2), wp)

	// Pure negative imaginary half-plane: use conjugation symmetry sqrt(conj(z)) = conj(sqrt(z)).
	if y.Hi.Sign() < 0 {
		res, err := z.Conj().Sqrt()
		if err != nil {
			return nil, err
		}
		return res.Conj(), nil
	}

	// Strictly upper half-plane (y.Lo > 0).
	if y.Lo.Sign() > 0 {
		if x.Lo.Sign() >= 0 {
			// Quadrant I (x >= 0, y > 0): cancellation-free u = sqrt((r+x)/2), v = y/(2u).
			uLo := sqrtPlusHalf(x.Lo, y.Lo, wp)
			uHi := sqrtPlusHalf(x.Hi, y.Hi, wp)
			denomLo := two.Mul(sqrtPlusHalf(x.Hi, y.Lo, wp))
			vLo, err := makeInterval(y.Lo, y.Lo, wp).Div(denomLo)
			if err != nil {
				return nil, err
			}
			denomHi := two.Mul(sqrtPlusHalf(x.Lo, y.Hi, wp))
			vHi, err := makeInterval(y.Hi, y.Hi, wp).Div(denomHi)
			if err != nil {
				return nil, err
			}
			return &ComplexIV{
				Re: makeInterval(uLo.Lo, uHi.Hi, p),
				Im: makeInterval(vLo.Lo, vHi.Hi, p),
			}, nil
		}
		if x.Hi.Sign() <= 0 {
			// Quadrant II (x <= 0, y > 0): cancellation-free v = sqrt((r-x)/2), u = y/(2v).
			vLo := sqrtMinusHalf(x.Hi, y.Lo, wp)
			vHi := sqrtMinusHalf(x.Lo, y.Hi, wp)
			denomLo := two.Mul(sqrtMinusHalf(x.Lo, y.Lo, wp))
			uLo, err := makeInterval(y.Lo, y.Lo, wp).Div(denomLo)
			if err != nil {
				return nil, err
			}
			denomHi := two.Mul(sqrtMinusHalf(x.Hi, y.Hi, wp))
			uHi, err := makeInterval(y.Hi, y.Hi, wp).Div(denomHi)
			if err != nil {
				return nil, err
			}
			return &ComplexIV{
				Re: makeInterval(uLo.Lo, uHi.Hi, p),
				Im: makeInterval(vLo.Lo, vHi.Hi, p),
			}, nil
		}
		// Straddles imaginary axis (x.Lo < 0 < x.Hi, y.Lo > 0).
		denomULo := two.Mul(sqrtMinusHalf(x.Lo, y.Lo, wp))
		uLo, err := makeInterval(y.Lo, y.Lo, wp).Div(denomULo)
		if err != nil {
			return nil, err
		}
		uHi := sqrtPlusHalf(x.Hi, y.Hi, wp)
		denomVLo := two.Mul(sqrtPlusHalf(x.Hi, y.Lo, wp))
		vLo, err := makeInterval(y.Lo, y.Lo, wp).Div(denomVLo)
		if err != nil {
			return nil, err
		}
		vHi := sqrtMinusHalf(x.Lo, y.Hi, wp)
		return &ComplexIV{
			Re: makeInterval(uLo.Lo, uHi.Hi, p),
			Im: makeInterval(vLo.Lo, vHi.Hi, p),
		}, nil
	}

	// Exact real axis (y == [0, 0]).
	if y.Lo.Sign() == 0 && y.Hi.Sign() == 0 {
		if x.Lo.Sign() >= 0 {
			re, err := x.Sqrt()
			if err != nil {
				return nil, err
			}
			return &ComplexIV{Re: re.RoundTo(p), Im: NewIntervalFromInt(NewInt(0), p)}, nil
		}
		if x.Hi.Sign() <= 0 {
			im, err := x.Neg().Sqrt()
			if err != nil {
				return nil, err
			}
			return &ComplexIV{Re: NewIntervalFromInt(NewInt(0), p), Im: im.RoundTo(p)}, nil
		}
		// x.Lo < 0 < x.Hi, y == 0.
		reHi, err := makeInterval(x.Hi, x.Hi, wp).Sqrt()
		if err != nil {
			return nil, err
		}
		imHi, err := makeInterval(x.Lo, x.Lo, wp).Neg().Sqrt()
		if err != nil {
			return nil, err
		}
		return &ComplexIV{
			Re: makeInterval(newLo(p).SetFloat64(0), reHi.Hi, p),
			Im: makeInterval(newLo(p).SetFloat64(0), imHi.Hi, p),
		}, nil
	}

	// Non-degenerate y containing 0 (y.Lo <= 0 <= y.Hi, y != [0, 0]).
	absYMax := y.Abs().Hi
	if x.Lo.Sign() >= 0 {
		uLo, err := makeInterval(x.Lo, x.Lo, wp).Sqrt()
		if err != nil {
			return nil, err
		}
		uHi := sqrtPlusHalf(x.Hi, absYMax, wp)
		vLo := newLo(p).SetFloat64(0)
		if y.Lo.Sign() < 0 {
			negYLo := newHi(wp).Neg(y.Lo)
			denom := two.Mul(sqrtPlusHalf(x.Lo, negYLo, wp))
			q, err := makeInterval(y.Lo, y.Lo, wp).Div(denom)
			if err != nil {
				return nil, err
			}
			vLo = newLo(p).Set(q.Lo)
		}
		vHi := newHi(p).SetFloat64(0)
		if y.Hi.Sign() > 0 {
			denom := two.Mul(sqrtPlusHalf(x.Lo, y.Hi, wp))
			q, err := makeInterval(y.Hi, y.Hi, wp).Div(denom)
			if err != nil {
				return nil, err
			}
			vHi = newHi(p).Set(q.Hi)
		}
		return &ComplexIV{
			Re: makeInterval(uLo.Lo, uHi.Hi, p),
			Im: makeInterval(vLo, vHi, p),
		}, nil
	}

	// x.Lo < 0 and y straddles or touches 0 (touches/crosses branch cut).
	var uHi *Interval
	if x.Hi.Sign() >= 0 {
		uHi = sqrtPlusHalf(x.Hi, absYMax, wp)
	} else {
		denom := two.Mul(sqrtMinusHalf(x.Hi, absYMax, wp))
		q, err := makeInterval(absYMax, absYMax, wp).Div(denom)
		if err != nil {
			return nil, err
		}
		uHi = q
	}
	vLo := newLo(p).SetFloat64(0)
	if y.Lo.Sign() < 0 {
		negYLo := newHi(wp).Neg(y.Lo)
		vLo = newLo(p).Neg(sqrtMinusHalf(x.Lo, negYLo, wp).Hi)
	}
	vHi := newHi(p).SetFloat64(0)
	if y.Hi.Sign() > 0 {
		vHi = newHi(p).Set(sqrtMinusHalf(x.Lo, y.Hi, wp).Hi)
	}
	return &ComplexIV{
		Re: makeInterval(newLo(p).SetFloat64(0), uHi.Hi, p),
		Im: makeInterval(vLo, vHi, p),
	}, nil
}

// PowInt returns a certified outward-rounded enclosure of a^n for integer n.
func (a *ComplexIV) PowInt(n int64) (*ComplexIV, error) {
	x := a.ensure()
	p := x.prec()
	if n == 0 {
		return NewComplexIV(NewIntervalFromInt(NewInt(1), p), NewIntervalFromInt(NewInt(0), p)), nil
	}
	if n > maxPowExp || n < -maxPowExp {
		return nil, fmt.Errorf("%w: %d exceeds %d", errExpLimit, n, maxPowExp)
	}
	if n < 0 {
		one := NewComplexIV(NewIntervalFromInt(NewInt(1), p), NewIntervalFromInt(NewInt(0), p))
		var err error
		x, err = one.Div(x)
		if err != nil {
			return nil, err
		}
		n = -n
	}
	if n == 1 {
		return x, nil
	}
	if n == 2 {
		return x.squareIV(), nil
	}
	res := NewComplexIV(NewIntervalFromInt(NewInt(1), p), NewIntervalFromInt(NewInt(0), p))
	base := x
	e := n
	for e > 0 {
		if e&1 == 1 {
			res = res.Mul(base)
		}
		e >>= 1
		if e > 0 {
			base = base.squareIV()
		}
	}
	return res, nil
}

// Pow returns a certified outward-rounded enclosure of a^b = exp(b * ln(a)).
// Uses PowInt when b is an exact real int64 point interval; otherwise requires (0, 0) not in a.
func (a *ComplexIV) Pow(b *ComplexIV) (*ComplexIV, error) {
	x, y := a.ensure(), b.ensure()
	if y.Im.Lo.Sign() == 0 && y.Im.Hi.Sign() == 0 &&
		y.Re.Lo.Cmp(y.Re.Hi) == 0 && y.Re.Lo.IsInt() {
		if ei, acc := y.Re.Lo.Int64(); acc == big.Exact {
			return x.PowInt(ei)
		}
	}
	if x.Abs2().ContainsZero() {
		return nil, fmt.Errorf("%w: complex power base contains zero: %s", errIntervalDomain, x.String())
	}
	absX, err := x.Abs()
	if err != nil {
		return nil, err
	}
	lnAbs, err := IVLn(absX)
	if err != nil {
		return nil, err
	}
	argX, err := x.Arg()
	if err != nil {
		return nil, err
	}
	lnX := &ComplexIV{Re: lnAbs, Im: argX}
	return y.Mul(lnX).Exp()
}

// CmpEq returns TriTrue iff both are identical point complex intervals,
// TriFalse if disjoint in either component, else TriUnknown.
func (a *ComplexIV) CmpEq(b *ComplexIV) TriBool {
	x, y := a.ensure(), b.ensure()
	reCmp := x.Re.CmpEq(y.Re)
	imCmp := x.Im.CmpEq(y.Im)
	if reCmp == TriFalse || imCmp == TriFalse {
		return TriFalse
	}
	if reCmp == TriTrue && imCmp == TriTrue {
		return TriTrue
	}
	return TriUnknown
}

// IsZero reports whether a is identically the point interval [0, 0]+[0, 0]i.
func (a *ComplexIV) IsZero() bool {
	x := a.ensure()
	return x.Re.Lo.Sign() == 0 && x.Re.Hi.Sign() == 0 &&
		x.Im.Lo.Sign() == 0 && x.Im.Hi.Sign() == 0
}

// ContainsZero reports whether 0 + 0i lies inside rectangle a.
func (a *ComplexIV) ContainsZero() bool {
	x := a.ensure()
	return x.Re.ContainsZero() && x.Im.ContainsZero()
}

// String formats a as "[reLo, reHi]+[imLo, imHi]i".
func (a *ComplexIV) String() string {
	x := a.ensure()
	return fmt.Sprintf("%s+%si", x.Re.String(), x.Im.String())
}

// ComplexFloat represents an IEEE-754 float64 complex number.
// No silent coercions to ComplexRat or ComplexIV are provided.
type ComplexFloat struct {
	Re float64
	Im float64
}

// NewComplexFloat constructs a ComplexFloat from real and imaginary float64 values.
func NewComplexFloat(re, im float64) ComplexFloat {
	return ComplexFloat{Re: re, Im: im}
}

// Add returns a + b.
func (a ComplexFloat) Add(b ComplexFloat) ComplexFloat {
	return ComplexFloat{Re: a.Re + b.Re, Im: a.Im + b.Im}
}

// Sub returns a - b.
func (a ComplexFloat) Sub(b ComplexFloat) ComplexFloat {
	return ComplexFloat{Re: a.Re - b.Re, Im: a.Im - b.Im}
}

// Neg returns -a.
func (a ComplexFloat) Neg() ComplexFloat {
	return ComplexFloat{Re: -a.Re, Im: -a.Im}
}

// Mul returns a * b.
func (a ComplexFloat) Mul(b ComplexFloat) ComplexFloat {
	return ComplexFloat{
		Re: a.Re*b.Re - a.Im*b.Im,
		Im: a.Re*b.Im + a.Im*b.Re,
	}
}

// Div returns a / b using overflow-safe complex division, returning an error if b == 0.
func (a ComplexFloat) Div(b ComplexFloat) (ComplexFloat, error) {
	if b.Re == 0 && b.Im == 0 {
		return ComplexFloat{}, errDivByZero
	}
	q := complex(a.Re, a.Im) / complex(b.Re, b.Im)
	return ComplexFloat{Re: real(q), Im: imag(q)}, nil
}

// Conj returns the complex conjugate a.Re - a.Im*i.
func (a ComplexFloat) Conj() ComplexFloat {
	return ComplexFloat{Re: a.Re, Im: -a.Im}
}

// Abs2 returns a.Re^2 + a.Im^2.
func (a ComplexFloat) Abs2() float64 {
	return a.Re*a.Re + a.Im*a.Im
}

// Abs returns |a| = math.Hypot(a.Re, a.Im).
func (a ComplexFloat) Abs() float64 {
	return math.Hypot(a.Re, a.Im)
}

// Arg returns arg(a) = math.Atan2(a.Im, a.Re) in [-pi, pi].
func (a ComplexFloat) Arg() float64 {
	return math.Atan2(a.Im, a.Re)
}

// Exp returns e^a via math/cmplx.Exp.
func (a ComplexFloat) Exp() ComplexFloat {
	e := cmplx.Exp(complex(a.Re, a.Im))
	return ComplexFloat{Re: real(e), Im: imag(e)}
}

// Sqrt returns the principal square root of a via math/cmplx.Sqrt.
func (a ComplexFloat) Sqrt() ComplexFloat {
	s := cmplx.Sqrt(complex(a.Re, a.Im))
	return ComplexFloat{Re: real(s), Im: imag(s)}
}

// PowInt returns a^n (0^0 == 1; negative n requires a != 0).
func (a ComplexFloat) PowInt(n int64) (ComplexFloat, error) {
	if n == 0 {
		return ComplexFloat{Re: 1, Im: 0}, nil
	}
	base := a
	var e uint64
	if n < 0 {
		if a.IsZero() {
			return ComplexFloat{}, errDivByZero
		}
		var err error
		base, err = ComplexFloat{Re: 1, Im: 0}.Div(a)
		if err != nil {
			return ComplexFloat{}, err
		}
		if n == math.MinInt64 {
			e = 1 << 63
		} else {
			e = uint64(-n)
		}
	} else {
		e = uint64(n)
	}
	res := ComplexFloat{Re: 1, Im: 0}
	for e > 0 {
		if e&1 == 1 {
			res = res.Mul(base)
		}
		e >>= 1
		if e > 0 {
			base = base.Mul(base)
		}
	}
	return res, nil
}

// Pow returns a^b via math/cmplx.Pow.
func (a ComplexFloat) Pow(b ComplexFloat) ComplexFloat {
	p := cmplx.Pow(complex(a.Re, a.Im), complex(b.Re, b.Im))
	return ComplexFloat{Re: real(p), Im: imag(p)}
}

// Equal reports whether a.Re == b.Re && a.Im == b.Im.
func (a ComplexFloat) Equal(b ComplexFloat) bool {
	return a.Re == b.Re && a.Im == b.Im
}

// IsZero reports whether a.Re == 0 && a.Im == 0.
func (a ComplexFloat) IsZero() bool {
	return a.Re == 0 && a.Im == 0
}

// String formats a as a compact complex number string.
func (a ComplexFloat) String() string {
	if a.Im == 0 {
		return strconv.FormatFloat(a.Re, 'g', -1, 64)
	}
	if a.Re == 0 {
		return strconv.FormatFloat(a.Im, 'g', -1, 64) + "i"
	}
	if a.Im > 0 || math.IsNaN(a.Im) {
		return fmt.Sprintf("%g+%gi", a.Re, a.Im)
	}
	return fmt.Sprintf("%g%gi", a.Re, a.Im)
}

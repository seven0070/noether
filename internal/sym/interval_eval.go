package sym

import (
	"errors"
	"fmt"
	"math/big"

	"noether/internal/num"
)

const defaultIVPrec uint = 128

func normIVPrec(prec uint) uint {
	if prec == 0 {
		return defaultIVPrec
	}
	if prec < 53 {
		return 53
	}
	return prec
}

func newF(prec uint, mode big.RoundingMode) *big.Float {
	return new(big.Float).SetPrec(prec).SetMode(mode)
}

func copyIV(a *num.Interval, prec uint) (*num.Interval, error) {
	if a == nil || a.Lo == nil || a.Hi == nil {
		return nil, errors.New("sym: nil interval")
	}
	if a.Lo.Cmp(a.Hi) > 0 {
		return nil, errors.New("sym: inverted interval (lo > hi)")
	}
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Set(a.Lo)
	hi := newF(p, big.ToPositiveInf).Set(a.Hi)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}, nil
}

func ivFromRat(r *big.Rat, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).SetRat(r)
	hi := newF(p, big.ToPositiveInf).SetRat(r)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivFromInt(n int64, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).SetInt64(n)
	hi := newF(p, big.ToPositiveInf).SetInt64(n)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivContainsZero(a *num.Interval) bool {
	return a.Lo.Sign() <= 0 && a.Hi.Sign() >= 0
}

func ivAdd(a, b *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Add(a.Lo, b.Lo)
	hi := newF(p, big.ToPositiveInf).Add(a.Hi, b.Hi)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivSub(a, b *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Sub(a.Lo, b.Hi)
	hi := newF(p, big.ToPositiveInf).Sub(a.Hi, b.Lo)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivNeg(a *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Neg(a.Hi)
	hi := newF(p, big.ToPositiveInf).Neg(a.Lo)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivMul(a, b *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	corners := [4][2]*big.Float{
		{a.Lo, b.Lo},
		{a.Lo, b.Hi},
		{a.Hi, b.Lo},
		{a.Hi, b.Hi},
	}
	lo := newF(p, big.ToNegativeInf).Mul(corners[0][0], corners[0][1])
	hi := newF(p, big.ToPositiveInf).Mul(corners[0][0], corners[0][1])
	for i := 1; i < 4; i++ {
		cl := newF(p, big.ToNegativeInf).Mul(corners[i][0], corners[i][1])
		ch := newF(p, big.ToPositiveInf).Mul(corners[i][0], corners[i][1])
		if cl.Cmp(lo) < 0 {
			lo = cl
		}
		if ch.Cmp(hi) > 0 {
			hi = ch
		}
	}
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivDiv(a, b *num.Interval, prec uint) (*num.Interval, error) {
	if ivContainsZero(b) {
		return nil, errors.New("sym: interval division by zero")
	}
	p := normIVPrec(prec)
	corners := [4][2]*big.Float{
		{a.Lo, b.Lo},
		{a.Lo, b.Hi},
		{a.Hi, b.Lo},
		{a.Hi, b.Hi},
	}
	lo := newF(p, big.ToNegativeInf).Quo(corners[0][0], corners[0][1])
	hi := newF(p, big.ToPositiveInf).Quo(corners[0][0], corners[0][1])
	for i := 1; i < 4; i++ {
		cl := newF(p, big.ToNegativeInf).Quo(corners[i][0], corners[i][1])
		ch := newF(p, big.ToPositiveInf).Quo(corners[i][0], corners[i][1])
		if cl.Cmp(lo) < 0 {
			lo = cl
		}
		if ch.Cmp(hi) > 0 {
			hi = ch
		}
	}
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}, nil
}

func ivAbs(a *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	if a.Lo.Sign() >= 0 {
		return &num.Interval{
			Lo:   newF(p, big.ToNegativeInf).Set(a.Lo),
			Hi:   newF(p, big.ToPositiveInf).Set(a.Hi),
			Prec: p,
		}
	}
	if a.Hi.Sign() <= 0 {
		return ivNeg(a, p)
	}
	nlo := newF(p, big.ToPositiveInf).Neg(a.Lo)
	hi := newF(p, big.ToPositiveInf).Set(a.Hi)
	if nlo.Cmp(hi) > 0 {
		hi = nlo
	}
	return &num.Interval{
		Lo:   newF(p, big.ToNegativeInf),
		Hi:   hi,
		Prec: p,
	}
}

func ivSqrt(a *num.Interval, prec uint) (*num.Interval, error) {
	if a.Lo.Sign() < 0 {
		return nil, errors.New("sym: interval sqrt domain error (lo < 0)")
	}
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Sqrt(a.Lo)
	hi := newF(p, big.ToPositiveInf).Sqrt(a.Hi)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}, nil
}

func ivPowUint(a *num.Interval, n uint64, prec uint) *num.Interval {
	p := normIVPrec(prec)
	if n == 0 {
		return ivFromInt(1, p)
	}
	if n == 1 {
		return &num.Interval{
			Lo:   newF(p, big.ToNegativeInf).Set(a.Lo),
			Hi:   newF(p, big.ToPositiveInf).Set(a.Hi),
			Prec: p,
		}
	}
	if n%2 == 0 {
		// Even power: minimum is 0 if interval spans 0.
		if a.Lo.Sign() <= 0 && a.Hi.Sign() >= 0 {
			loMag := newF(p, big.ToPositiveInf).Neg(a.Lo)
			maxMag := newF(p, big.ToPositiveInf).Set(a.Hi)
			if loMag.Cmp(maxMag) > 0 {
				maxMag = loMag
			}
			hi := ivPowPosMonotone(&num.Interval{Lo: maxMag, Hi: maxMag, Prec: p}, n, p).Hi
			return &num.Interval{Lo: newF(p, big.ToNegativeInf), Hi: hi, Prec: p}
		}
		if a.Hi.Sign() < 0 {
			return ivPowPosMonotone(ivNeg(a, p), n, p)
		}
		return ivPowPosMonotone(a, n, p)
	}
	// Odd power: strictly increasing on all of R.
	lo := ivPowScalar(a.Lo, n, p, big.ToNegativeInf)
	hi := ivPowScalar(a.Hi, n, p, big.ToPositiveInf)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivPowScalar(x *big.Float, n uint64, prec uint, mode big.RoundingMode) *big.Float {
	if x.Sign() == 0 {
		return newF(prec, mode)
	}
	if x.Sign() < 0 {
		// For odd n, x^n = -(|x|^n); flip rounding mode when negating.
		oppMode := big.ToPositiveInf
		if mode == big.ToPositiveInf {
			oppMode = big.ToNegativeInf
		}
		pos := newF(prec, oppMode).Neg(x)
		res := ivPowPosScalar(pos, n, prec, oppMode)
		return newF(prec, mode).Neg(res)
	}
	return ivPowPosScalar(x, n, prec, mode)
}

func ivPowPosScalar(x *big.Float, n uint64, prec uint, mode big.RoundingMode) *big.Float {
	res := newF(prec, mode).SetInt64(1)
	base := newF(prec, mode).Set(x)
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

func ivPowPosMonotone(a *num.Interval, n uint64, prec uint) *num.Interval {
	lo := ivPowPosScalar(a.Lo, n, prec, big.ToNegativeInf)
	hi := ivPowPosScalar(a.Hi, n, prec, big.ToPositiveInf)
	return &num.Interval{Lo: lo, Hi: hi, Prec: prec}
}

func ivPowInt(a *num.Interval, n int64, prec uint) (*num.Interval, error) {
	if n == 0 {
		return ivFromInt(1, prec), nil
	}
	if n > 0 {
		return ivPowUint(a, uint64(n), prec), nil
	}
	if ivContainsZero(a) {
		return nil, errors.New("sym: interval division by zero in negative power")
	}
	pos := ivPowUint(a, uint64(-n), prec)
	return ivDiv(ivFromInt(1, prec), pos, prec)
}

func ivUnion(a, b *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Set(a.Lo)
	if b.Lo.Cmp(lo) < 0 {
		lo.Set(b.Lo)
	}
	hi := newF(p, big.ToPositiveInf).Set(a.Hi)
	if b.Hi.Cmp(hi) > 0 {
		hi.Set(b.Hi)
	}
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivWiden(a *num.Interval, rem *big.Float, prec uint) *num.Interval {
	p := normIVPrec(prec)
	r := newF(p, big.ToPositiveInf).Set(rem)
	lo := newF(p, big.ToNegativeInf).Sub(a.Lo, r)
	hi := newF(p, big.ToPositiveInf).Add(a.Hi, r)
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivClamp(a *num.Interval, loLim, hiLim int64, prec uint) *num.Interval {
	p := normIVPrec(prec)
	lo := newF(p, big.ToNegativeInf).Set(a.Lo)
	hi := newF(p, big.ToPositiveInf).Set(a.Hi)
	l := newF(p, big.ToNegativeInf).SetInt64(loLim)
	h := newF(p, big.ToPositiveInf).SetInt64(hiLim)
	if lo.Cmp(l) < 0 {
		lo = l
	}
	if hi.Cmp(h) > 0 {
		hi = h
	}
	return &num.Interval{Lo: lo, Hi: hi, Prec: p}
}

func ivRemTol(prec uint) *big.Float {
	p := normIVPrec(prec)
	tol := newF(p, big.ToPositiveInf).SetInt64(1)
	tol.SetMantExp(tol, -int(p+16))
	return tol
}

// ivExpScalar computes a rigorous enclosure of exp(x) for a point value x.
func ivExpScalar(x *big.Float, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	if x.Sign() == 0 {
		return ivFromInt(1, prec)
	}
	// Choose k >= 0 such that |r| = |x| / 2^k <= 1/2.
	absX := newF(wp, big.ToPositiveInf).Abs(x)
	k := 0
	half := newF(wp, big.ToPositiveInf).SetFloat64(0.5)
	for absX.Cmp(half) > 0 {
		absX.SetMantExp(absX, -1)
		k++
	}
	r := newF(wp, big.ToNegativeInf).Set(x)
	rHi := newF(wp, big.ToPositiveInf).Set(x)
	if k > 0 {
		r.SetMantExp(r, -k)
		rHi.SetMantExp(rHi, -k)
	}
	rIV := &num.Interval{Lo: r, Hi: rHi, Prec: wp}

	sum := ivFromInt(1, wp)
	term := ivFromInt(1, wp)
	tol := ivRemTol(prec)
	absR := ivAbs(rIV, wp).Hi
	for n := int64(1); n < 10000; n++ {
		term = ivMul(term, rIV, wp)
		var err error
		term, err = ivDiv(term, ivFromInt(n, wp), wp)
		if err != nil {
			break
		}
		sum = ivAdd(sum, term, wp)
		// Remainder bound: |R_n(r)| <= 2 * |r|^(n+1) / (n+1)!
		tAbs := ivAbs(term, wp).Hi
		rem := newF(wp, big.ToPositiveInf).Mul(tAbs, absR)
		rem.Mul(rem, newF(wp, big.ToPositiveInf).SetInt64(2))
		rem.Quo(rem, newF(wp, big.ToNegativeInf).SetInt64(n+1))
		if rem.Cmp(tol) <= 0 {
			sum = ivWiden(sum, rem, wp)
			break
		}
	}
	for i := 0; i < k; i++ {
		sum = ivMul(sum, sum, wp)
	}
	if sum.Lo.Sign() < 0 {
		sum.Lo = newF(wp, big.ToNegativeInf)
	}
	res, _ := copyIV(sum, prec)
	return res
}

// ivExp computes an outward-rounded enclosure of exp(a).
// Since exp is strictly increasing on R, exp([lo, hi]) = [exp(lo).Lo, exp(hi).Hi].
func ivExp(a *num.Interval, prec uint) *num.Interval {
	lo := ivExpScalar(a.Lo, prec).Lo
	hi := ivExpScalar(a.Hi, prec).Hi
	return &num.Interval{Lo: lo, Hi: hi, Prec: normIVPrec(prec)}
}

// ivAtanh computes an outward-rounded enclosure of atanh(u) for |u| <= 1/2.
func ivAtanh(u *num.Interval, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	u2 := ivMul(u, u, wp)
	sum := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(u.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(u.Hi),
		Prec: wp,
	}
	pow := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(u.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(u.Hi),
		Prec: wp,
	}
	tol := ivRemTol(prec)
	// Series: sum_{k=0}^N u^(2k+1)/(2k+1). Tail bounded by |u|^(2N+3)/(2N+3) * 1/(1-u^2).
	uAbs := ivAbs(u, wp).Hi
	oneMinusU2 := newF(wp, big.ToNegativeInf).Sub(
		newF(wp, big.ToNegativeInf).SetInt64(1),
		newF(wp, big.ToPositiveInf).Mul(uAbs, uAbs),
	)
	for k := int64(1); k < 10000; k++ {
		pow = ivMul(pow, u2, wp)
		term, _ := ivDiv(pow, ivFromInt(2*k+1, wp), wp)
		sum = ivAdd(sum, term, wp)
		rem := newF(wp, big.ToPositiveInf).Mul(ivAbs(pow, wp).Hi, uAbs)
		rem.Mul(rem, uAbs)
		rem.Quo(rem, newF(wp, big.ToNegativeInf).SetInt64(2*k+3))
		rem.Quo(rem, oneMinusU2)
		if rem.Cmp(tol) <= 0 {
			sum = ivWiden(sum, rem, wp)
			break
		}
	}
	res, _ := copyIV(sum, prec)
	return res
}

func ivLn2(prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	oneThird := ivFromRat(big.NewRat(1, 3), wp)
	t := ivAtanh(oneThird, wp)
	res := ivMul(ivFromInt(2, wp), t, wp)
	out, _ := copyIV(res, prec)
	return out
}

// ivLnScalar computes a rigorous enclosure of ln(x) for x > 0.
func ivLnScalar(x *big.Float, prec uint) (*num.Interval, error) {
	if x.Sign() <= 0 {
		return nil, errors.New("sym: interval ln domain error (x <= 0)")
	}
	wp := normIVPrec(prec) + 24
	mant := newF(wp, big.ToNegativeInf).Set(x)
	mantHi := newF(wp, big.ToPositiveInf).Set(x)
	k := mant.MantExp(mant)
	kHi := mantHi.MantExp(mantHi)
	if kHi != k {
		mantHi.SetMantExp(mantHi, kHi-k)
	}
	// mant is in [0.5, 1.0). Adjust so m in [0.75, 1.5].
	t075 := newF(wp, big.ToPositiveInf).SetFloat64(0.75)
	if mant.Cmp(t075) < 0 {
		mant.SetMantExp(mant, 1)
		mantHi.SetMantExp(mantHi, 1)
		k--
	}
	mIV := &num.Interval{Lo: mant, Hi: mantHi, Prec: wp}
	one := ivFromInt(1, wp)
	u, err := ivDiv(ivSub(mIV, one, wp), ivAdd(mIV, one, wp), wp)
	if err != nil {
		return nil, err
	}
	lnM := ivMul(ivFromInt(2, wp), ivAtanh(u, wp), wp)
	if k != 0 {
		lnM = ivAdd(lnM, ivMul(ivFromInt(int64(k), wp), ivLn2(wp), wp), wp)
	}
	return copyIV(lnM, prec)
}

func ivLn(a *num.Interval, prec uint) (*num.Interval, error) {
	if a.Lo.Sign() <= 0 {
		return nil, errors.New("sym: interval ln domain error (lo <= 0)")
	}
	loIV, err := ivLnScalar(a.Lo, prec)
	if err != nil {
		return nil, err
	}
	hiIV, err := ivLnScalar(a.Hi, prec)
	if err != nil {
		return nil, err
	}
	return &num.Interval{Lo: loIV.Lo, Hi: hiIV.Hi, Prec: normIVPrec(prec)}, nil
}

// ivAtanPoint computes atan(1/d) for integer d >= 5 via alternating series.
func ivAtanInvInt(d int64, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	x := ivFromRat(big.NewRat(1, d), wp)
	x2 := ivMul(x, x, wp)
	sum := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(x.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(x.Hi),
		Prec: wp,
	}
	pow := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(x.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(x.Hi),
		Prec: wp,
	}
	tol := ivRemTol(prec)
	for k := int64(1); k < 10000; k++ {
		pow = ivMul(pow, x2, wp)
		term, _ := ivDiv(pow, ivFromInt(2*k+1, wp), wp)
		if k%2 == 1 {
			sum = ivSub(sum, term, wp)
		} else {
			sum = ivAdd(sum, term, wp)
		}
		if ivAbs(term, wp).Hi.Cmp(tol) <= 0 {
			// Alternating series: exact remainder bounded by next term magnitude.
			sum = ivWiden(sum, ivAbs(term, wp).Hi, wp)
			break
		}
	}
	res, _ := copyIV(sum, prec)
	return res
}

// ivPi returns a rigorous enclosure of pi using Machin's formula: 16*atan(1/5) - 4*atan(1/239).
func ivPi(prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	a := ivMul(ivFromInt(16, wp), ivAtanInvInt(5, wp), wp)
	b := ivMul(ivFromInt(4, wp), ivAtanInvInt(239, wp), wp)
	res, _ := copyIV(ivSub(a, b, wp), prec)
	return res
}

// ivSinReduced computes sin(r) for |r| <= pi/2 via alternating Taylor series.
func ivSinReduced(r *num.Interval, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	r2 := ivMul(r, r, wp)
	sum := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(r.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(r.Hi),
		Prec: wp,
	}
	term := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(r.Lo),
		Hi:   newF(wp, big.ToPositiveInf).Set(r.Hi),
		Prec: wp,
	}
	tol := ivRemTol(prec)
	for k := int64(1); k < 10000; k++ {
		term = ivMul(term, r2, wp)
		denom := (2 * k) * (2*k + 1)
		term, _ = ivDiv(term, ivFromInt(denom, wp), wp)
		if k%2 == 1 {
			sum = ivSub(sum, term, wp)
		} else {
			sum = ivAdd(sum, term, wp)
		}
		if ivAbs(term, wp).Hi.Cmp(tol) <= 0 {
			sum = ivWiden(sum, ivAbs(term, wp).Hi, wp)
			break
		}
	}
	return ivClamp(sum, -1, 1, prec)
}

// ivCosReduced computes cos(r) for |r| <= pi/2 via alternating Taylor series.
func ivCosReduced(r *num.Interval, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 24
	r2 := ivMul(r, r, wp)
	sum := ivFromInt(1, wp)
	term := ivFromInt(1, wp)
	tol := ivRemTol(prec)
	for k := int64(1); k < 10000; k++ {
		term = ivMul(term, r2, wp)
		denom := (2*k - 1) * (2 * k)
		term, _ = ivDiv(term, ivFromInt(denom, wp), wp)
		if k%2 == 1 {
			sum = ivSub(sum, term, wp)
		} else {
			sum = ivAdd(sum, term, wp)
		}
		if ivAbs(term, wp).Hi.Cmp(tol) <= 0 {
			sum = ivWiden(sum, ivAbs(term, wp).Hi, wp)
			break
		}
	}
	return ivClamp(sum, -1, 1, prec)
}

// ivSinPoint computes a rigorous enclosure of sin(x) at a point float x.
func ivSinPoint(x *big.Float, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 48
	pi := ivPi(wp)
	piOver2, _ := ivDiv(pi, ivFromInt(2, wp), wp)
	xIV := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).Set(x),
		Hi:   newF(wp, big.ToPositiveInf).Set(x),
		Prec: wp,
	}
	qIV, err := ivDiv(xIV, piOver2, wp)
	if err != nil {
		return ivFromRat(big.NewRat(0, 1), prec)
	}
	mid := newF(wp, big.ToNearestEven).Add(qIV.Lo, qIV.Hi)
	mid.SetMantExp(mid, -1)
	kBig, _ := mid.Int(nil)
	kIV := &num.Interval{
		Lo:   newF(wp, big.ToNegativeInf).SetInt(kBig),
		Hi:   newF(wp, big.ToPositiveInf).SetInt(kBig),
		Prec: wp,
	}
	r := ivSub(xIV, ivMul(kIV, piOver2, wp), wp)
	// Ensure reduced argument stays small; otherwise conservatively return [-1, 1].
	if ivAbs(r, wp).Hi.Cmp(newF(wp, big.ToPositiveInf).SetFloat64(1.5)) > 0 {
		return &num.Interval{Lo: newF(prec, big.ToNegativeInf).SetInt64(-1), Hi: newF(prec, big.ToPositiveInf).SetInt64(1), Prec: normIVPrec(prec)}
	}
	mod := new(big.Int).Mod(kBig, big.NewInt(4)).Int64()
	var res *num.Interval
	switch mod {
	case 0:
		res = ivSinReduced(r, wp)
	case 1:
		res = ivCosReduced(r, wp)
	case 2:
		res = ivNeg(ivSinReduced(r, wp), wp)
	case 3:
		res = ivNeg(ivCosReduced(r, wp), wp)
	}
	out, _ := copyIV(res, prec)
	return ivClamp(out, -1, 1, prec)
}

func ivContainsCritical(a *num.Interval, offset, period *num.Interval, prec uint) bool {
	wp := normIVPrec(prec) + 24
	// Check if there exists integer k such that lo <= offset + k*period <= hi.
	shifted := ivSub(a, offset, wp)
	kRange, err := ivDiv(shifted, period, wp)
	if err != nil {
		return true
	}
	kLo, accLo := kRange.Lo.Int(nil)
	if accLo == big.Below {
		kLo.Add(kLo, big.NewInt(1))
	}
	kHi, accHi := kRange.Hi.Int(nil)
	if accHi == big.Above {
		kHi.Sub(kHi, big.NewInt(1))
	}
	// Be conservative if boundary rounding could hide an integer.
	kLo.Sub(kLo, big.NewInt(1))
	kHi.Add(kHi, big.NewInt(1))
	for k := new(big.Int).Set(kLo); k.Cmp(kHi) <= 0; k.Add(k, big.NewInt(1)) {
		kIV := &num.Interval{
			Lo:   newF(wp, big.ToNegativeInf).SetInt(k),
			Hi:   newF(wp, big.ToPositiveInf).SetInt(k),
			Prec: wp,
		}
		pt := ivAdd(offset, ivMul(kIV, period, wp), wp)
		if pt.Hi.Cmp(a.Lo) >= 0 && pt.Lo.Cmp(a.Hi) <= 0 {
			return true
		}
		if k.Cmp(new(big.Int).Add(kLo, big.NewInt(8))) > 0 {
			return true
		}
	}
	return false
}

func ivSin(a *num.Interval, prec uint) *num.Interval {
	p := normIVPrec(prec)
	wp := p + 32
	pi := ivPi(wp)
	twoPi := ivMul(ivFromInt(2, wp), pi, wp)
	width := ivSub(a, &num.Interval{Lo: a.Lo, Hi: a.Lo, Prec: wp}, wp).Hi
	if width.Cmp(twoPi.Lo) >= 0 {
		return &num.Interval{Lo: newF(p, big.ToNegativeInf).SetInt64(-1), Hi: newF(p, big.ToPositiveInf).SetInt64(1), Prec: p}
	}
	sLo := ivSinPoint(a.Lo, wp)
	sHi := ivSinPoint(a.Hi, wp)
	res := ivUnion(sLo, sHi, wp)
	piOver2, _ := ivDiv(pi, ivFromInt(2, wp), wp)
	threePiOver2 := ivMul(ivFromInt(3, wp), piOver2, wp)
	if ivContainsCritical(a, piOver2, twoPi, wp) {
		res = ivUnion(res, ivFromInt(1, wp), wp)
	}
	if ivContainsCritical(a, threePiOver2, twoPi, wp) {
		res = ivUnion(res, ivFromInt(-1, wp), wp)
	}
	return ivClamp(res, -1, 1, p)
}

func ivCos(a *num.Interval, prec uint) *num.Interval {
	wp := normIVPrec(prec) + 32
	piOver2, _ := ivDiv(ivPi(wp), ivFromInt(2, wp), wp)
	return ivSin(ivAdd(a, piOver2, wp), prec)
}

func ivPowRat(a *num.Interval, r *big.Rat, prec uint) (*num.Interval, error) {
	if n, ok := isRatInt(r); ok {
		return ivPowInt(a, n, prec)
	}
	q := r.Denom()
	p := r.Num()
	// Even denominator requires non-negative base.
	if new(big.Int).And(q, big.NewInt(1)).Sign() == 0 && a.Lo.Sign() < 0 {
		return nil, errors.New("sym: even-denominator rational power of negative interval")
	}
	if a.Lo.Sign() > 0 {
		lnA, err := ivLn(a, prec+24)
		if err != nil {
			return nil, err
		}
		prod := ivMul(lnA, ivFromRat(r, prec+24), prec+24)
		return ivExp(prod, prec), nil
	}
	if a.Lo.Sign() == 0 {
		if r.Sign() < 0 {
			return nil, errors.New("sym: division by zero in interval power")
		}
		if a.Hi.Sign() == 0 {
			return ivFromInt(0, prec), nil
		}
		lnHi, err := ivLnScalar(a.Hi, prec+24)
		if err != nil {
			return nil, err
		}
		hi := ivExp(ivMul(lnHi, ivFromRat(r, prec+24), prec+24), prec).Hi
		return &num.Interval{Lo: newF(normIVPrec(prec), big.ToNegativeInf), Hi: hi, Prec: normIVPrec(prec)}, nil
	}
	// Odd denominator with negative values allowed.
	if r.Sign() < 0 && ivContainsZero(a) {
		return nil, errors.New("sym: division by zero in negative rational power")
	}
	absIV := ivAbs(a, prec+24)
	lnAbs, err := ivLn(absIV, prec+24)
	if err != nil {
		return nil, err
	}
	mag := ivExp(ivMul(lnAbs, ivFromRat(new(big.Rat).Abs(r), prec+24), prec+24), prec)
	if a.Hi.Sign() <= 0 {
		// Entirely negative.
		pOdd := new(big.Int).And(p, big.NewInt(1)).Sign() != 0
		res := mag
		if pOdd {
			res = ivNeg(mag, prec)
		}
		if r.Sign() < 0 {
			return ivDiv(ivFromInt(1, prec), res, prec)
		}
		return res, nil
	}
	// Spans zero with positive odd-denom rational exponent.
	pOdd := new(big.Int).And(p, big.NewInt(1)).Sign() != 0
	if pOdd {
		return &num.Interval{
			Lo:   newF(normIVPrec(prec), big.ToNegativeInf).Neg(mag.Hi),
			Hi:   newF(normIVPrec(prec), big.ToPositiveInf).Set(mag.Hi),
			Prec: normIVPrec(prec),
		}, nil
	}
	return &num.Interval{
		Lo:   newF(normIVPrec(prec), big.ToNegativeInf),
		Hi:   newF(normIVPrec(prec), big.ToPositiveInf).Set(mag.Hi),
		Prec: normIVPrec(prec),
	}, nil
}

// EvalInterval evaluates e using sound outward-rounded interval arithmetic at precision prec (>= 53, default 128).
func EvalInterval(e Expr, env map[string]*num.Interval, prec uint) (*num.Interval, error) {
	if e == nil {
		return nil, errors.New("sym: nil expression")
	}
	p := normIVPrec(prec)
	switch x := e.(type) {
	case *ConstExpr:
		return ivFromRat(x.Val, p), nil
	case *VarExpr:
		iv, ok := env[x.Name]
		if !ok {
			return nil, fmt.Errorf("sym: unbound variable %q", x.Name)
		}
		return copyIV(iv, p)
	case *AddExpr:
		acc := ivFromInt(0, p)
		for _, t := range x.Terms {
			v, err := EvalInterval(t, env, p)
			if err != nil {
				return nil, err
			}
			acc = ivAdd(acc, v, p)
		}
		return acc, nil
	case *MulExpr:
		acc := ivFromInt(1, p)
		for _, f := range x.Factors {
			v, err := EvalInterval(f, env, p)
			if err != nil {
				return nil, err
			}
			acc = ivMul(acc, v, p)
		}
		return acc, nil
	case *PowExpr:
		b, err := EvalInterval(x.Base, env, p)
		if err != nil {
			return nil, err
		}
		if ec, ok := x.Exp.(*ConstExpr); ok {
			return ivPowRat(b, ec.Val, p)
		}
		ex, err := EvalInterval(x.Exp, env, p)
		if err != nil {
			return nil, err
		}
		lnB, err := ivLn(b, p+24)
		if err != nil {
			return nil, err
		}
		return ivExp(ivMul(lnB, ex, p+24), p), nil
	case *CallExpr:
		if len(x.Args) != 1 {
			return nil, fmt.Errorf("sym: function %q expects 1 argument, got %d", x.Fn, len(x.Args))
		}
		a, err := EvalInterval(x.Args[0], env, p)
		if err != nil {
			return nil, err
		}
		switch x.Fn {
		case "sin":
			return ivSin(a, p), nil
		case "cos":
			return ivCos(a, p), nil
		case "tan":
			s := ivSin(a, p)
			c := ivCos(a, p)
			return ivDiv(s, c, p)
		case "exp":
			return ivExp(a, p), nil
		case "ln":
			return ivLn(a, p)
		case "sqrt":
			return ivSqrt(a, p)
		case "abs":
			return ivAbs(a, p), nil
		default:
			return nil, fmt.Errorf("sym: unsupported function %q", x.Fn)
		}
	default:
		return nil, fmt.Errorf("sym: unknown expr node %T", e)
	}
}

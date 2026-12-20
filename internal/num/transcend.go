package num

import (
	"fmt"
	"math/big"
)

// pow2Threshold returns 2^(-bits) rounded UP so comparisons against remainder bounds are sound.
func pow2Threshold(bits uint, wp uint) *big.Float {
	f := newHi(wp).SetFloat64(1)
	return f.SetMantExp(f, -int(bits))
}

// expandSym widens iv outward symmetrically by [-errBound, +errBound].
func expandSym(iv *Interval, errBound *big.Float) *Interval {
	p := normPrec(iv.Prec)
	b := newHi(p).Abs(errBound)
	lo := newLo(p).Sub(iv.Lo, b)
	hi := newHi(p).Add(iv.Hi, b)
	return &Interval{Lo: lo, Hi: hi, Prec: p}
}

// IVConstE computes a certified outward-rounded enclosure of Euler's constant e.
// Uses sum_{k=0}^N 1/k! with rigorous remainder 0 < R_N < 1/(N! * N).
func IVConstE(prec uint) *Interval {
	p := normPrec(prec)
	wp := p + 32
	thresh := pow2Threshold(p+16, wp)

	sum := NewIntervalFromInt(NewInt(1), wp) // k = 0
	fact := big.NewInt(1)
	for k := int64(1); ; k++ {
		fact.Mul(fact, big.NewInt(k))
		term := oneDivBigInt(fact, wp)
		sum = sum.Add(term)

		// Remainder upper bound: 1 / (k! * k).
		denom := new(big.Int).Mul(fact, big.NewInt(k))
		remHi := newHi(wp).Quo(newHi(wp).SetFloat64(1), newLo(wp).SetInt(denom))
		if remHi.Cmp(thresh) < 0 {
			res := &Interval{
				Lo:   newLo(wp).Set(sum.Lo),
				Hi:   newHi(wp).Add(sum.Hi, remHi),
				Prec: wp,
			}
			return res.RoundTo(p)
		}
	}
}

func oneDivBigInt(d *big.Int, wp uint) *Interval {
	l := newLo(wp).Quo(newLo(wp).SetFloat64(1), newHi(wp).SetInt(d))
	h := newHi(wp).Quo(newHi(wp).SetFloat64(1), newLo(wp).SetInt(d))
	return &Interval{Lo: l, Hi: h, Prec: wp}
}

// ivAtanRecip computes a certified outward-rounded enclosure of atan(1/m) for integer m >= 2.
// Alternating series: atan(1/m) = sum_{k=0}^N (-1)^k / ((2k+1)*m^(2k+1)).
// Alternating remainder: 0 < (-1)^(N+1) R_N < 1 / ((2N+3) * m^(2N+3)).
func ivAtanRecip(m int64, wp uint, targetBits uint) *Interval {
	thresh := pow2Threshold(targetBits, wp)
	mBig := big.NewInt(m)
	m2 := new(big.Int).Mul(mBig, mBig)
	pow := new(big.Int).Set(mBig) // m^(2k+1)

	sum := NewIntervalFromInt(NewInt(0), wp)
	for k := int64(0); ; k++ {
		denom := new(big.Int).Mul(big.NewInt(2*k+1), pow)
		term := oneDivBigInt(denom, wp)
		if k%2 == 0 {
			sum = sum.Add(term)
		} else {
			sum = sum.Sub(term)
		}
		// Next term magnitude bounds |R_k|.
		pow.Mul(pow, m2)
		nextDenom := new(big.Int).Mul(big.NewInt(2*k+3), pow)
		remHi := newHi(wp).Quo(newHi(wp).SetFloat64(1), newLo(wp).SetInt(nextDenom))
		if remHi.Cmp(thresh) < 0 {
			if (k+1)%2 == 0 {
				// Remainder is positive: [0, remHi].
				return &Interval{
					Lo:   newLo(wp).Set(sum.Lo),
					Hi:   newHi(wp).Add(sum.Hi, remHi),
					Prec: wp,
				}
			}
			// Remainder is negative: [-remHi, 0].
			return &Interval{
				Lo:   newLo(wp).Sub(sum.Lo, remHi),
				Hi:   newHi(wp).Set(sum.Hi),
				Prec: wp,
			}
		}
	}
}

// IVConstPi computes a certified outward-rounded enclosure of pi via Machin's formula:
// pi = 16*atan(1/5) - 4*atan(1/239).
func IVConstPi(prec uint) *Interval {
	p := normPrec(prec)
	wp := p + 32
	t1 := ivAtanRecip(5, wp, p+24).Mul(NewIntervalFromInt(NewInt(16), wp))
	t2 := ivAtanRecip(239, wp, p+24).Mul(NewIntervalFromInt(NewInt(4), wp))
	return t1.Sub(t2).RoundTo(p)
}

// IVLn2 computes a certified outward-rounded enclosure of ln(2) = 2*atanh(1/3).
// Tail bound: R_N <= (1/(2N+3)) * (1/3)^(2N+3) * (9/8).
func IVLn2(prec uint) *Interval {
	p := normPrec(prec)
	wp := p + 32
	thresh := pow2Threshold(p+20, wp)

	three := big.NewInt(3)
	nine := big.NewInt(9)
	pow := new(big.Int).Set(three) // 3^(2k+1)
	sum := NewIntervalFromInt(NewInt(0), wp)

	for k := int64(0); ; k++ {
		denom := new(big.Int).Mul(big.NewInt(2*k+1), pow)
		sum = sum.Add(oneDivBigInt(denom, wp))

		pow.Mul(pow, nine)
		nextDenom := new(big.Int).Mul(big.NewInt(2*k+3), pow)
		// (1/nextDenom) * (9/8) = 9 / (8 * nextDenom)
		remHi := newHi(wp).Quo(newHi(wp).SetFloat64(9), newLo(wp).SetInt(new(big.Int).Lsh(nextDenom, 3)))
		if remHi.Cmp(thresh) < 0 {
			res := &Interval{
				Lo:   newLo(wp).Set(sum.Lo),
				Hi:   newHi(wp).Add(sum.Hi, remHi),
				Prec: wp,
			}
			return res.Mul(NewIntervalFromInt(NewInt(2), wp)).RoundTo(p)
		}
	}
}

// IVExp computes a certified outward-rounded enclosure of exp(x).
// Uses argument halving |r| = |x|/2^k <= 1/2, Taylor remainder |R_N(r)| <= 2*|r|^(N+1)/(N+1)!,
// and k squarings. Evaluates exp(|v|) and inverts for negative v to avoid cancellation.
func IVExp(x *Interval) (*Interval, error) {
	a := x.ensure()
	p := normPrec(a.Prec)
	if !a.IsFinite() {
		return nil, fmt.Errorf("%w: exp of non-finite interval %s", errIntervalDomain, a.String())
	}
	loIV := expPoint(a.Lo, p)
	hiIV := expPoint(a.Hi, p)
	return &Interval{
		Lo:   newLo(p).Set(loIV.Lo),
		Hi:   newHi(p).Set(hiIV.Hi),
		Prec: p,
	}, nil
}

func expPoint(v *big.Float, targetPrec uint) *Interval {
	if v.Sign() == 0 {
		return NewIntervalFromInt(NewInt(1), targetPrec)
	}
	neg := v.Sign() < 0
	absV := new(big.Float).SetPrec(normPrec(v.Prec())).Abs(v)

	// Find k >= 0 such that |v|/2^k <= 1/2.
	exp := absV.MantExp(nil) // absV in [0.5, 1) * 2^exp
	k := 0
	if exp > -1 {
		k = exp + 1
	}
	wp := targetPrec + uint(k) + 32
	if wp < MinPrec+32 {
		wp = MinPrec + 32
	}
	thresh := pow2Threshold(wp-12, wp)

	// Exact binary scaling r = absV * 2^(-k) (<= 0.5).
	// math/big.Float.SetMantExp(x, e) computes x * 2^e (adds e to x's exponent).
	rLo := newLo(wp).Set(absV)
	rLo.SetMantExp(rLo, -k)
	rHi := newHi(wp).Set(absV)
	rHi.SetMantExp(rHi, -k)
	r := &Interval{Lo: rLo, Hi: rHi, Prec: wp}

	// Taylor series sum_{n=0}^N r^n / n! (all terms non-negative!).
	sum := NewIntervalFromInt(NewInt(1), wp)
	term := NewIntervalFromInt(NewInt(1), wp)
	rPowHi := newHi(wp).Set(rHi)
	fact := big.NewInt(1)
	for n := int64(1); ; n++ {
		nIV := NewIntervalFromInt(NewInt(n), wp)
		var err error
		term, err = term.Mul(r).Div(nIV)
		if err != nil {
			panic(err)
		}
		sum = sum.Add(term)

		// Remainder bound: 2 * rHi^(n+1) / (n+1)!
		fact.Mul(fact, big.NewInt(n))
		rPowHi.Mul(rPowHi, rHi)
		nextFact := new(big.Int).Mul(fact, big.NewInt(n+1))
		numHi := newHi(wp).Mul(newHi(wp).SetFloat64(2), rPowHi)
		remHi := newHi(wp).Quo(numHi, newLo(wp).SetInt(nextFact))
		if remHi.Cmp(thresh) < 0 {
			sum = &Interval{
				Lo:   newLo(wp).Set(sum.Lo),
				Hi:   newHi(wp).Add(sum.Hi, remHi),
				Prec: wp,
			}
			break
		}
	}

	// Square k times to undo halving.
	for i := 0; i < k; i++ {
		sum = sum.Mul(sum)
	}
	if neg {
		inv, err := NewIntervalFromInt(NewInt(1), wp).Div(sum)
		if err == nil {
			sum = inv
		}
	}
	if sum.Lo.Sign() < 0 {
		sum.Lo.SetFloat64(0)
	}
	return sum.RoundTo(targetPrec)
}

// IVLn computes a certified outward-rounded enclosure of ln(x) for x > 0.
// Uses binary reduction x = m * 2^k with m in [0.75, 1.5], u = (m-1)/(m+1) (|u| <= 1/5),
// and remainder |R_N| <= (2*|u|^(2N+3)/(2N+3)) * (25/24).
func IVLn(x *Interval) (*Interval, error) {
	a := x.ensure()
	p := normPrec(a.Prec)
	if a.Lo.Sign() <= 0 || !a.IsFinite() {
		return nil, fmt.Errorf("%w: ln requires strictly positive finite interval, got %s", errIntervalDomain, a.String())
	}
	loIV := lnPoint(a.Lo, p)
	hiIV := lnPoint(a.Hi, p)
	return &Interval{
		Lo:   newLo(p).Set(loIV.Lo),
		Hi:   newHi(p).Set(hiIV.Hi),
		Prec: p,
	}, nil
}

func lnPoint(v *big.Float, targetPrec uint) *Interval {
	// Extract exact binary decomposition v = mant * 2^k with mant in [0.5, 1).
	vPrec := normPrec(v.Prec())
	mant := new(big.Float).SetPrec(vPrec)
	k := v.MantExp(mant)
	// Shift to [0.75, 1.5] so |u| = |(m-1)/(m+1)| <= 1/5.
	threeQuarters := new(big.Float).SetPrec(vPrec).SetFloat64(0.75)
	if mant.Cmp(threeQuarters) < 0 {
		mant.SetMantExp(mant, 1)
		k--
	}

	extra := uint(0)
	absK := k
	if absK < 0 {
		absK = -absK
	}
	for absK > 0 {
		extra++
		absK >>= 1
	}
	wp := targetPrec + extra + 32
	if wp < vPrec+32 {
		wp = vPrec + 32
	}
	thresh := pow2Threshold(wp-12, wp)

	m := makeInterval(mant, mant, wp)
	one := NewIntervalFromInt(NewInt(1), wp)
	u, err := m.Sub(one).Div(m.Add(one))
	if err != nil {
		panic(err)
	}
	u2 := u.Mul(u)
	absUHi := newHi(wp).Set(u.Abs().Hi)
	absU2Hi := newHi(wp).Mul(absUHi, absUHi)
	powUHi := newHi(wp).Set(absUHi) // |u|^(2n+1)

	sum := NewIntervalFromInt(NewInt(0), wp)
	uPow := u
	for n := int64(0); ; n++ {
		denom := NewIntervalFromInt(NewInt(2*n+1), wp)
		term, err := uPow.Div(denom)
		if err != nil {
			panic(err)
		}
		sum = sum.Add(term)

		// Remainder: (2 * |u|^(2n+3) / (2n+3)) * (25/24)
		powUHi.Mul(powUHi, absU2Hi)
		remNum := newHi(wp).Mul(newHi(wp).SetFloat64(50), powUHi)
		remDen := newLo(wp).Mul(newLo(wp).SetFloat64(24), newLo(wp).SetInt64(2*n+3))
		remHi := newHi(wp).Quo(remNum, remDen)
		if remHi.Cmp(thresh) < 0 {
			lnM := sum.Mul(NewIntervalFromInt(NewInt(2), wp))
			lnM = expandSym(lnM, remHi)
			if k == 0 {
				return lnM.RoundTo(targetPrec)
			}
			ln2 := IVLn2(wp)
			kIV := NewIntervalFromInt(NewInt(int64(k)), wp)
			return lnM.Add(kIV.Mul(ln2)).RoundTo(targetPrec)
		}
		uPow = uPow.Mul(u2)
	}
}

// IVSin computes a certified outward-rounded enclosure of sin(x).
// Handles wide intervals (width >= 2*pi -> [-1, 1]), quadrant reduction with adaptive precision,
// critical-point clamping (pi/2 + 2k*pi -> +1, -pi/2 + 2k*pi -> -1), and clamping to [-1, 1].
func IVSin(x *Interval) (*Interval, error) {
	return trigRange(x, true)
}

// IVCos computes a certified outward-rounded enclosure of cos(x).
// Handles wide intervals (width >= 2*pi -> [-1, 1]), quadrant reduction with adaptive precision,
// critical-point clamping (2k*pi -> +1, (2k+1)*pi -> -1), and clamping to [-1, 1].
func IVCos(x *Interval) (*Interval, error) {
	return trigRange(x, false)
}

// IVTan computes a certified outward-rounded enclosure of tan(x) = sin(x)/cos(x).
// Returns an error if cos(x) contains zero (pole inside interval).
func IVTan(x *Interval) (*Interval, error) {
	a := x.ensure()
	s, err := IVSin(a)
	if err != nil {
		return nil, err
	}
	c, err := IVCos(a)
	if err != nil {
		return nil, err
	}
	if c.ContainsZero() {
		return nil, fmt.Errorf("%w: tan pole inside interval %s", errIntervalDomain, a.String())
	}
	return s.Div(c)
}

func trigRange(x *Interval, isSin bool) (*Interval, error) {
	a := x.ensure()
	p := normPrec(a.Prec)
	if !a.IsFinite() {
		return NewIntervalFromEndpoints(big.NewRat(-1, 1), big.NewRat(1, 1), p)
	}
	// Adaptive working precision accounts for magnitude of endpoints during range reduction.
	extra := uint(0)
	maxExp := a.Lo.MantExp(nil)
	if e := a.Hi.MantExp(nil); e > maxExp {
		maxExp = e
	}
	if maxExp > 0 {
		extra = uint(maxExp)
	}
	wp := p + extra + 48
	pi := IVConstPi(wp)
	twoPi := pi.Mul(NewIntervalFromInt(NewInt(2), wp))

	// If width >= 2*pi.Lo, guaranteed to cover a full period -> [-1, 1].
	if a.WidthBig().Cmp(twoPi.Lo) >= 0 {
		return makeInterval(newLo(p).SetFloat64(-1), newHi(p).SetFloat64(1), p), nil
	}

	sLo := trigPoint(a.Lo, isSin, wp)
	sHi := trigPoint(a.Hi, isSin, wp)
	res := sLo.Hull(sHi)

	// Check critical points inside [a.Lo, a.Hi].
	if isSin {
		// Maximum +1 at pi/2 + 2k*pi.
		if containsShiftedMultiple(a, pi, big.NewRat(1, 2), wp) {
			res.Hi = newHi(wp).SetFloat64(1)
		}
		// Minimum -1 at 3*pi/2 + 2k*pi.
		if containsShiftedMultiple(a, pi, big.NewRat(3, 2), wp) {
			res.Lo = newLo(wp).SetFloat64(-1)
		}
	} else {
		// Maximum +1 at 0 + 2k*pi.
		if containsShiftedMultiple(a, pi, big.NewRat(0, 1), wp) {
			res.Hi = newHi(wp).SetFloat64(1)
		}
		// Minimum -1 at pi + 2k*pi.
		if containsShiftedMultiple(a, pi, big.NewRat(1, 1), wp) {
			res.Lo = newLo(wp).SetFloat64(-1)
		}
	}

	// Clamp to [-1, 1].
	negOne := newLo(wp).SetFloat64(-1)
	posOne := newHi(wp).SetFloat64(1)
	if res.Lo.Cmp(negOne) < 0 {
		res.Lo = negOne
	}
	if res.Hi.Cmp(posOne) > 0 {
		res.Hi = posOne
	}
	return res.RoundTo(p), nil
}

// containsShiftedMultiple reports whether interval a may contain (shift + 2k)*pi for some integer k.
func containsShiftedMultiple(a *Interval, pi *Interval, shift *big.Rat, wp uint) bool {
	twoPi := pi.Mul(NewIntervalFromInt(NewInt(2), wp))
	offset := pi.Mul(NewIntervalFromBigRat(shift, wp))
	// (a - offset) / (2*pi) contains an integer k?
	kIV, err := a.RoundTo(wp).Sub(offset).Div(twoPi)
	if err != nil {
		return true
	}
	// Check floor(kIV.Lo) <= floor(kIV.Hi) or if kIV.Lo is an integer.
	kLoR, _ := kIV.Lo.Rat(nil)
	kHiR, _ := kIV.Hi.Rat(nil)
	loRat := &Rat{V: kLoR}
	hiRat := &Rat{V: kHiR}
	cLo := loRat.Ceil()
	fHi := hiRat.Floor()
	return cLo.Cmp(fHi) <= 0
}

// trigPoint evaluates sin(v) or cos(v) using quadrant reduction into |r| <= pi/4 + eps <= 1.
func trigPoint(v *big.Float, isSin bool, wp uint) *Interval {
	if v.Sign() == 0 {
		if isSin {
			return NewIntervalFromInt(NewInt(0), wp)
		}
		return NewIntervalFromInt(NewInt(1), wp)
	}
	pi := IVConstPi(wp)
	halfPi := pi.Mul(NewIntervalFromRat(NewRat(1, 2), wp))
	halfPiMid := halfPi.Midpoint()

	// Nearest integer q = round(v / (pi/2)).
	vWp := new(big.Float).SetPrec(wp).Set(v)
	ratio := new(big.Float).SetPrec(wp).Quo(vWp, halfPiMid)
	q := roundNearestBigInt(ratio)

	vIV := makeInterval(vWp, vWp, wp)
	qIV := NewIntervalFromInt(&Int{V: q}, wp)
	r := vIV.Sub(qIV.Mul(halfPi))

	// Ensure |r| <= 1; if reduction uncertainty exceeded 1, fall back safely to [-1, 1].
	one := newHi(wp).SetFloat64(1)
	if r.Abs().Hi.Cmp(one) > 0 {
		return makeInterval(newLo(wp).SetFloat64(-1), newHi(wp).SetFloat64(1), wp)
	}

	// q mod 4 in {0, 1, 2, 3}.
	mod4 := new(big.Int).Mod(q, big.NewInt(4)).Int64()
	if isSin {
		switch mod4 {
		case 0:
			return sinReduced(r, wp)
		case 1:
			return cosReduced(r, wp)
		case 2:
			return sinReduced(r, wp).Neg()
		default: // 3
			return cosReduced(r, wp).Neg()
		}
	}
	switch mod4 {
	case 0:
		return cosReduced(r, wp)
	case 1:
		return sinReduced(r, wp).Neg()
	case 2:
		return cosReduced(r, wp).Neg()
	default: // 3
		return sinReduced(r, wp)
	}
}

func roundNearestBigInt(f *big.Float) *big.Int {
	r, _ := f.Rat(nil)
	if r == nil {
		return big.NewInt(0)
	}
	half := big.NewRat(1, 2)
	if r.Sign() >= 0 {
		shifted := new(big.Rat).Add(r, half)
		return (&Rat{V: shifted}).Floor().V
	}
	shifted := new(big.Rat).Sub(r, half)
	return (&Rat{V: shifted}).Ceil().V
}

// sinReduced evaluates sin(r) for |r| <= 1.
// Alternating remainder: |R_N| <= |r|^(2N+3) / (2N+3)!.
func sinReduced(r *Interval, wp uint) *Interval {
	thresh := pow2Threshold(wp-12, wp)
	r2 := r.Mul(r)
	absRHi := newHi(wp).Set(r.Abs().Hi)
	absR2Hi := newHi(wp).Mul(absRHi, absRHi)
	powHi := newHi(wp).Set(absRHi)
	fact := big.NewInt(1)

	sum := NewIntervalFromInt(NewInt(0), wp)
	rPow := r
	for k := int64(0); ; k++ {
		term, err := rPow.Div(NewIntervalFromInt(&Int{V: fact}, wp))
		if err != nil {
			panic(err)
		}
		if k%2 == 0 {
			sum = sum.Add(term)
		} else {
			sum = sum.Sub(term)
		}
		// Remainder bound: |r|^(2k+3) / (2k+3)!.
		powHi.Mul(powHi, absR2Hi)
		nextFact := new(big.Int).Mul(fact, big.NewInt(2*k+2))
		nextFact.Mul(nextFact, big.NewInt(2*k+3))
		remHi := newHi(wp).Quo(powHi, newLo(wp).SetInt(nextFact))
		if remHi.Cmp(thresh) < 0 {
			return expandSym(sum, remHi)
		}
		fact = nextFact
		rPow = rPow.Mul(r2)
	}
}

// cosReduced evaluates cos(r) for |r| <= 1.
// Alternating remainder: |R_N| <= |r|^(2N+2) / (2N+2)!.
func cosReduced(r *Interval, wp uint) *Interval {
	thresh := pow2Threshold(wp-12, wp)
	r2 := r.Mul(r)
	absRHi := newHi(wp).Set(r.Abs().Hi)
	absR2Hi := newHi(wp).Mul(absRHi, absRHi)
	powHi := newHi(wp).SetFloat64(1)
	fact := big.NewInt(1)

	sum := NewIntervalFromInt(NewInt(1), wp)
	rPow := NewIntervalFromInt(NewInt(1), wp)
	for k := int64(1); ; k++ {
		rPow = rPow.Mul(r2)
		fact.Mul(fact, big.NewInt(2*k-1))
		fact.Mul(fact, big.NewInt(2*k))
		term, err := rPow.Div(NewIntervalFromInt(&Int{V: fact}, wp))
		if err != nil {
			panic(err)
		}
		if k%2 == 0 {
			sum = sum.Add(term)
		} else {
			sum = sum.Sub(term)
		}
		// Remainder bound: |r|^(2k+2) / (2k+2)!.
		powHi.Mul(powHi, absR2Hi)
		nextFact := new(big.Int).Mul(fact, big.NewInt(2*k+1))
		nextFact.Mul(nextFact, big.NewInt(2*k+2))
		remHi := newHi(wp).Quo(powHi, newLo(wp).SetInt(nextFact))
		if remHi.Cmp(thresh) < 0 {
			return expandSym(sum, remHi)
		}
	}
}

func ivHalfPi(wp uint) *Interval {
	return IVConstPi(wp).Mul(NewIntervalFromRat(NewRat(1, 2), wp))
}

func ivThirdPi(wp uint) *Interval {
	pi := IVConstPi(wp)
	res, err := pi.Div(NewIntervalFromInt(NewInt(3), wp))
	if err != nil {
		panic(err)
	}
	return res
}

func ivSixthPi(wp uint) *Interval {
	pi := IVConstPi(wp)
	res, err := pi.Div(NewIntervalFromInt(NewInt(6), wp))
	if err != nil {
		panic(err)
	}
	return res
}

// atanPi6Transform computes t = (sqrt(3)*u - 1) / (sqrt(3) + u) = sqrt(3) - 4 / (sqrt(3) + u).
// Writing it in single-occurrence form avoids interval dependency widening on u.
func atanPi6Transform(u *Interval, wp uint) *Interval {
	sqrt3, err := NewIntervalFromInt(NewInt(3), wp).Sqrt()
	if err != nil {
		panic(err)
	}
	four := NewIntervalFromInt(NewInt(4), wp)
	q, err := four.Div(sqrt3.Add(u))
	if err != nil {
		panic(err)
	}
	return sqrt3.Sub(q)
}

// atanSeries evaluates atan(u) for |u| < 1 (callers reduce to |u| <= 0.27)
// using the alternating Taylor series sum_{k=0}^N (-1)^k * u^(2k+1) / (2k+1)
// with remainder bound |R_N| <= |u|.Hi^(2N+3) / (2N+3).
func atanSeries(u *Interval, wp uint, targetBits uint) *Interval {
	if u.Lo.Sign() == 0 && u.Hi.Sign() == 0 {
		return NewIntervalFromInt(NewInt(0), wp)
	}
	absU := u.Abs()
	absUHi := newHi(wp).Set(absU.Hi)
	if absUHi.Cmp(newHi(wp).SetFloat64(1)) >= 0 {
		panic("num: atanSeries requires |u| < 1")
	}
	absU2Hi := newHi(wp).Mul(absUHi, absUHi)
	powHi := newHi(wp).Set(absUHi) // |u|^(2k+1) rounded UP

	var thresh *big.Float
	if u.ContainsZero() {
		thresh = pow2Threshold(targetBits, wp)
	} else {
		rel := newLo(wp).SetFloat64(1)
		rel.SetMantExp(rel, -int(targetBits))
		thresh = newLo(wp).Mul(newLo(wp).Set(absU.Lo), rel)
		if thresh.Sign() <= 0 {
			thresh = pow2Threshold(targetBits, wp)
		}
	}

	u2 := u.Mul(u)
	sum := NewIntervalFromInt(NewInt(0), wp)
	uPow := u
	for k := int64(0); ; k++ {
		term, err := uPow.Div(NewIntervalFromInt(NewInt(2*k+1), wp))
		if err != nil {
			panic(err)
		}
		if k%2 == 0 {
			sum = sum.Add(term)
		} else {
			sum = sum.Sub(term)
		}
		powHi.Mul(powHi, absU2Hi)
		remHi := newHi(wp).Quo(powHi, newLo(wp).SetInt64(2*k+3))
		if remHi.Cmp(thresh) < 0 {
			return expandSym(sum, remHi)
		}
		uPow = uPow.Mul(u2)
	}
}

func atanPoint(v *big.Float, targetPrec uint) *Interval {
	if v.Sign() == 0 {
		return NewIntervalFromInt(NewInt(0), targetPrec)
	}
	neg := v.Sign() < 0
	wp := maxPrec(targetPrec, v.Prec()) + 64
	if v.IsInf() {
		halfPi := ivHalfPi(wp)
		if neg {
			return halfPi.Neg().RoundTo(targetPrec)
		}
		return halfPi.RoundTo(targetPrec)
	}

	absV := new(big.Float).SetPrec(normPrec(v.Prec())).Abs(v)
	vIV := makeInterval(absV, absV, wp)
	one := NewIntervalFromInt(NewInt(1), wp)
	redThresh := newHi(wp).SetFloat64(0.27)

	var res *Interval
	if vIV.Lo.Cmp(one.Lo) > 0 {
		// |v| > 1: u = 1/|v| in (0, 1).
		u, err := one.Div(vIV)
		if err != nil {
			panic(err)
		}
		if u.Abs().Hi.Cmp(redThresh) <= 0 {
			// atan(|v|) = pi/2 - atan(u)
			res = ivHalfPi(wp).Sub(atanSeries(u, wp, wp-16))
		} else {
			// atan(|v|) = pi/3 - atan((sqrt(3)*u - 1)/(sqrt(3) + u))
			t := atanPi6Transform(u, wp)
			res = ivThirdPi(wp).Sub(atanSeries(t, wp, wp-16))
		}
	} else {
		// 0 < |v| <= 1.
		if vIV.Hi.Cmp(redThresh) <= 0 {
			res = atanSeries(vIV, wp, wp-16)
		} else {
			// atan(|v|) = pi/6 + atan((sqrt(3)*|v| - 1)/(sqrt(3) + |v|))
			t := atanPi6Transform(vIV, wp)
			res = ivSixthPi(wp).Add(atanSeries(t, wp, wp-16))
		}
	}
	if neg {
		res = res.Neg()
	}
	return res.RoundTo(targetPrec)
}

// IVAtan computes a certified outward-rounded enclosure of atan(x) in [-pi/2, pi/2].
// Uses odd symmetry, reciprocal reduction atan(x) = pi/2 - atan(1/x) for |x| > 1,
// and pi/6 reduction atan(x) = pi/6 + atan((sqrt(3)*x - 1)/(sqrt(3) + x)) near 1.
func IVAtan(x *Interval) (*Interval, error) {
	a := x.ensure()
	p := normPrec(a.Prec)
	loIV := atanPoint(a.Lo, p)
	hiIV := atanPoint(a.Hi, p)
	res := &Interval{
		Lo:   newLo(p).Set(loIV.Lo),
		Hi:   newHi(p).Set(hiIV.Hi),
		Prec: p,
	}
	halfPi := ivHalfPi(p + 32).RoundTo(p)
	negHalfPiLo := newLo(p).Neg(halfPi.Hi)
	if res.Lo.Cmp(negHalfPiLo) < 0 {
		res.Lo = negHalfPiLo
	}
	if res.Hi.Cmp(halfPi.Hi) > 0 {
		res.Hi = newHi(p).Set(halfPi.Hi)
	}
	return res, nil
}

// IVAtan2 computes a certified outward-rounded enclosure of atan2(y, x) in [-pi, pi].
// Returns an error for the undefined origin point ([0, 0], [0, 0]).
// Boxes straddling the negative x-axis branch cut soundly enclose [-pi, pi].
func IVAtan2(y, x *Interval) (*Interval, error) {
	yi := y.ensure()
	xi := x.ensure()
	p := maxPrec(yi.Prec, xi.Prec)
	wp := p + 32
	pi := IVConstPi(wp)
	halfPi := ivHalfPi(wp)
	negHalfPi := halfPi.Neg()

	if !yi.IsFinite() || !xi.IsFinite() {
		return pi.Neg().Hull(pi).RoundTo(p), nil
	}

	yZero := yi.Lo.Sign() == 0 && yi.Hi.Sign() == 0
	xZero := xi.Lo.Sign() == 0 && xi.Hi.Sign() == 0
	if xZero && yZero {
		return nil, fmt.Errorf("%w: atan2(0, 0) is undefined", errIntervalDomain)
	}

	yW := yi.RoundTo(wp)
	xW := xi.RoundTo(wp)

	clamp := func(res *Interval) *Interval {
		piP := pi.RoundTo(p)
		out := res.RoundTo(p)
		negPiLo := newLo(p).Neg(piP.Hi)
		if out.Lo.Cmp(negPiLo) < 0 {
			out.Lo = negPiLo
		}
		if out.Hi.Cmp(piP.Hi) > 0 {
			out.Hi = newHi(p).Set(piP.Hi)
		}
		return out
	}

	// Exact y = 0 axis.
	if yZero {
		if xW.Hi.Sign() < 0 {
			return pi.RoundTo(p), nil
		}
		if xW.Lo.Sign() >= 0 {
			return NewIntervalFromInt(NewInt(0), p), nil
		}
		// x straddles 0 with y = 0: angles are 0 (x > 0) and pi (x < 0).
		return makeInterval(newLo(p).SetFloat64(0), pi.RoundTo(p).Hi, p), nil
	}

	// Strictly right half-plane (x > 0): atan2(y, x) = atan(y / x).
	if xW.Lo.Sign() > 0 {
		q, err := yW.Div(xW)
		if err != nil {
			return nil, err
		}
		res, err := IVAtan(q)
		if err != nil {
			return nil, err
		}
		return clamp(res), nil
	}

	// Strictly upper half-plane (y > 0): atan2(y, x) = pi/2 - atan(x / y).
	if yW.Lo.Sign() > 0 {
		q, err := xW.Div(yW)
		if err != nil {
			return nil, err
		}
		at, err := IVAtan(q)
		if err != nil {
			return nil, err
		}
		return clamp(halfPi.Sub(at)), nil
	}

	// Strictly lower half-plane (y < 0): atan2(y, x) = -pi/2 - atan(x / y).
	if yW.Hi.Sign() < 0 {
		q, err := xW.Div(yW)
		if err != nil {
			return nil, err
		}
		at, err := IVAtan(q)
		if err != nil {
			return nil, err
		}
		return clamp(negHalfPi.Sub(at)), nil
	}

	// Remaining cases have x.Lo <= 0, y.Lo <= 0 <= y.Hi, and not y == [0, 0].
	if yW.Lo.Sign() == 0 {
		// y = [0, yHi] with yHi > 0.
		if xW.Lo.Sign() >= 0 {
			// x = [0, xHi].
			if xW.Hi.Sign() == 0 {
				return halfPi.RoundTo(p), nil
			}
			return makeInterval(newLo(p).SetFloat64(0), halfPi.RoundTo(p).Hi, p), nil
		}
		if xW.Hi.Sign() <= 0 {
			// Quadrant II touching axes: [pi/2 - atan(xHi / yHi), pi].
			var lo *big.Float
			if xW.Hi.Sign() == 0 {
				lo = halfPi.Lo
			} else {
				q, err := makeInterval(xW.Hi, xW.Hi, wp).Div(makeInterval(yW.Hi, yW.Hi, wp))
				if err != nil {
					return nil, err
				}
				at, err := IVAtan(q)
				if err != nil {
					return nil, err
				}
				lo = halfPi.Sub(at).Lo
			}
			return clamp(makeInterval(lo, pi.Hi, wp)), nil
		}
		// x.Lo < 0 < x.Hi, y = [0, yHi]: [0, pi].
		return makeInterval(newLo(p).SetFloat64(0), pi.RoundTo(p).Hi, p), nil
	}

	if yW.Hi.Sign() == 0 {
		// y = [yLo, 0] with yLo < 0.
		if xW.Lo.Sign() >= 0 {
			// x = [0, xHi].
			if xW.Hi.Sign() == 0 {
				return negHalfPi.RoundTo(p), nil
			}
			return makeInterval(negHalfPi.RoundTo(p).Lo, newHi(p).SetFloat64(0), p), nil
		}
		// x.Lo < 0 with y = [yLo, 0]: contains negative x-axis (atan2(0, x<0) = +pi)
		// and lower half-plane approaching -pi, so [-pi, pi] preserves inclusion monotonicity.
		return pi.Neg().Hull(pi).RoundTo(p), nil
	}

	// y.Lo < 0 < y.Hi.
	if xW.Lo.Sign() >= 0 {
		// x = [0, xHi]: right half-plane touching y-axis.
		return negHalfPi.Hull(halfPi).RoundTo(p), nil
	}
	// Crosses negative x-axis branch cut.
	return pi.Neg().Hull(pi).RoundTo(p), nil
}

// expm1Pos computes a certified outward-rounded enclosure of exp(z) - 1 for 0 < z <= 1.
// All Taylor series terms z^n / n! (n >= 1) are strictly positive (zero cancellation).
// Remainder bound: 0 < R_N <= 2 * z^(N+1) / (N+1)! (using newLo denominator).
func expm1Pos(z *big.Float, wp uint) *Interval {
	zIV := makeInterval(z, z, wp)
	zLo := newLo(wp).Set(zIV.Lo)
	zHi := newHi(wp).Set(zIV.Hi)

	rel := newLo(wp).SetFloat64(1)
	rel.SetMantExp(rel, -int(wp-16))
	thresh := newLo(wp).Mul(zLo, rel)
	if thresh.Sign() <= 0 {
		thresh = pow2Threshold(wp-16, wp)
	}

	sum := NewIntervalFromInt(NewInt(0), wp)
	term := NewIntervalFromInt(NewInt(1), wp)
	zPowHi := newHi(wp).Set(zHi)
	fact := big.NewInt(1)
	for n := int64(1); ; n++ {
		var err error
		term, err = term.Mul(zIV).Div(NewIntervalFromInt(NewInt(n), wp))
		if err != nil {
			panic(err)
		}
		sum = sum.Add(term)

		fact.Mul(fact, big.NewInt(n))
		zPowHi.Mul(zPowHi, zHi)
		nextFact := new(big.Int).Mul(fact, big.NewInt(n+1))
		numHi := newHi(wp).Mul(newHi(wp).SetFloat64(2), zPowHi)
		remHi := newHi(wp).Quo(numHi, newLo(wp).SetInt(nextFact))
		if remHi.Cmp(thresh) < 0 {
			return &Interval{
				Lo:   newLo(wp).Set(sum.Lo),
				Hi:   newHi(wp).Add(sum.Hi, remHi),
				Prec: wp,
			}
		}
	}
}

func tanhPoint(v *big.Float, targetPrec uint) *Interval {
	if v.Sign() == 0 {
		return NewIntervalFromInt(NewInt(0), targetPrec)
	}
	neg := v.Sign() < 0
	if v.IsInf() {
		if neg {
			return NewIntervalFromInt(NewInt(-1), targetPrec)
		}
		return NewIntervalFromInt(NewInt(1), targetPrec)
	}

	wp := maxPrec(targetPrec, v.Prec()) + 32
	absV := new(big.Float).SetPrec(wp).Abs(v)
	twoV := newHi(wp).SetMantExp(absV, 1) // 2*|v| rounded UP
	twoVLo := newLo(wp).SetMantExp(absV, 1)

	var res *Interval
	// If 2*|v| >= targetPrec + 16, since e > 2: 0 < 2/(e^(2|v|)+1) < 2^(1 - 2|v|) <= 2^(-(targetPrec+15)).
	cutoff := newHi(wp).SetUint64(uint64(targetPrec) + 16)
	if twoVLo.Cmp(cutoff) >= 0 {
		one := newHi(wp).SetFloat64(1)
		errBound := pow2Threshold(targetPrec+15, wp)
		lo := newLo(wp).Sub(newLo(wp).SetFloat64(1), errBound)
		res = &Interval{Lo: lo, Hi: one, Prec: wp}
	} else if absV.Cmp(new(big.Float).SetPrec(wp).SetFloat64(0.5)) < 0 {
		// Small |v| < 0.5: 0 < 2|v| <= 1. Use cancellation-free expm1(2|v|) and monotone t/(t+2).
		t := expm1Pos(twoVLo, wp)
		tHiIV := expm1Pos(twoV, wp)
		two := NewIntervalFromInt(NewInt(2), wp)
		loIV, err := makeInterval(t.Lo, t.Lo, wp).Div(makeInterval(t.Lo, t.Lo, wp).Add(two))
		if err != nil {
			panic(err)
		}
		hiIV, err := makeInterval(tHiIV.Hi, tHiIV.Hi, wp).Div(makeInterval(tHiIV.Hi, tHiIV.Hi, wp).Add(two))
		if err != nil {
			panic(err)
		}
		res = &Interval{Lo: loIV.Lo, Hi: hiIV.Hi, Prec: wp}
	} else {
		// Moderate |v| >= 0.5: tanh(|v|) = 1 - 2 / (exp(2|v|) + 1), zero cancellation.
		e2v := expPoint(twoVLo, wp).Hull(expPoint(twoV, wp))
		one := NewIntervalFromInt(NewInt(1), wp)
		two := NewIntervalFromInt(NewInt(2), wp)
		frac, err := two.Div(e2v.Add(one))
		if err != nil {
			panic(err)
		}
		res = one.Sub(frac)
	}

	if res.Lo.Sign() < 0 {
		res.Lo.SetFloat64(0)
	}
	oneHi := newHi(wp).SetFloat64(1)
	if res.Hi.Cmp(oneHi) > 0 {
		res.Hi = oneHi
	}
	if neg {
		res = res.Neg()
	}
	return res.RoundTo(targetPrec)
}

// IVTanh computes a certified outward-rounded enclosure of tanh(x) in [-1, 1].
// Uses cancellation-free expm1(2|x|)/(expm1(2|x|)+2) near zero, 1 - 2/(exp(2|x|)+1)
// for moderate arguments, and the certified tail bound 1 - 2^(1-2|x|) < tanh(|x|) < 1
// for large arguments to prevent overflow.
func IVTanh(x *Interval) (*Interval, error) {
	a := x.ensure()
	p := normPrec(a.Prec)
	loIV := tanhPoint(a.Lo, p)
	hiIV := tanhPoint(a.Hi, p)
	res := &Interval{
		Lo:   newLo(p).Set(loIV.Lo),
		Hi:   newHi(p).Set(hiIV.Hi),
		Prec: p,
	}
	negOne := newLo(p).SetFloat64(-1)
	posOne := newHi(p).SetFloat64(1)
	if res.Lo.Cmp(negOne) < 0 {
		res.Lo = negOne
	}
	if res.Hi.Cmp(posOne) > 0 {
		res.Hi = posOne
	}
	return res, nil
}


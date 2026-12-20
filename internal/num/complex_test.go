package num

import (
	"errors"
	"math"
	"math/big"
	"math/cmplx"
	"testing"
)

func mustIVFloat(t *testing.T, f float64, prec uint) *Interval {
	t.Helper()
	iv, err := NewIntervalFromFloatExact(f, prec)
	if err != nil {
		t.Fatalf("NewIntervalFromFloatExact(%v): %v", f, err)
	}
	return iv
}

func assertIVMatchesFloat(t *testing.T, iv *Interval, want float64, label string) {
	t.Helper()
	// Account for IEEE-754 float64 rounding of reference values (up to 4 ULP for composed cmplx ops).
	loF, hiF := want, want
	for i := 0; i < 4; i++ {
		loF = math.Nextafter(loF, math.Inf(-1))
		hiF = math.Nextafter(hiF, math.Inf(1))
	}
	w, err := NewInterval(big.NewFloat(loF), big.NewFloat(hiF), maxPrec(iv.Prec, 128))
	if err != nil {
		t.Fatalf("%s: bad want %v: %v", label, want, err)
	}
	if _, ok := iv.Intersect(w); !ok {
		t.Fatalf("%s: interval %s does not overlap float64 ref %.17g (+/-4 ULP %s)", label, iv.String(), want, w.String())
	}
}

func assertIVEnclosesDec(t *testing.T, iv *Interval, loDec, hiDec string, label string) {
	t.Helper()
	lo, err := ParseDec(loDec)
	if err != nil {
		t.Fatalf("%s: parse lo %q: %v", label, loDec, err)
	}
	hi, err := ParseDec(hiDec)
	if err != nil {
		t.Fatalf("%s: parse hi %q: %v", label, hiDec, err)
	}
	ref, err := NewIntervalFromEndpoints(lo.ToBigRat(), hi.ToBigRat(), iv.Prec)
	if err != nil {
		t.Fatalf("%s: ref interval: %v", label, err)
	}
	if _, ok := iv.Intersect(ref); !ok {
		t.Fatalf("%s: interval %s does not overlap ref [%s, %s]", label, iv.String(), loDec, hiDec)
	}
}

func assertIVContainsRat(t *testing.T, iv *Interval, want *Rat, label string) {
	t.Helper()
	if !iv.ContainsRat(want) {
		t.Fatalf("%s: interval %s does not contain exact %s", label, iv.String(), want.String())
	}
}

func TestComplexRatExactOps(t *testing.T) {
	a := NewComplexRat(NewRat(1, 1), NewRat(2, 1))  // 1+2i
	b := NewComplexRat(NewRat(3, 1), NewRat(-4, 1)) // 3-4i

	prod := a.Mul(b)
	wantProd := NewComplexRat(NewRat(11, 1), NewRat(2, 1))
	if !prod.Equal(wantProd) {
		t.Fatalf("(1+2i)*(3-4i) = %s, want %s", prod, wantProd)
	}
	if prod.String() != "11+2i" {
		t.Fatalf("prod.String() = %q, want %q", prod.String(), "11+2i")
	}

	quot, err := prod.Div(b)
	if err != nil {
		t.Fatalf("div failed: %v", err)
	}
	if !quot.Equal(a) {
		t.Fatalf("(11+2i)/(3-4i) = %s, want %s", quot, a)
	}

	sum := a.Add(b)
	if !sum.Equal(NewComplexRat(NewRat(4, 1), NewRat(-2, 1))) {
		t.Fatalf("sum = %s, want 4-2i", sum)
	}
	diff := a.Sub(b)
	if !diff.Equal(NewComplexRat(NewRat(-2, 1), NewRat(6, 1))) {
		t.Fatalf("diff = %s, want -2+6i", diff)
	}
	if !a.Neg().Equal(NewComplexRat(NewRat(-1, 1), NewRat(-2, 1))) {
		t.Fatalf("neg = %s, want -1-2i", a.Neg())
	}
	if !a.Conj().Equal(NewComplexRat(NewRat(1, 1), NewRat(-2, 1))) {
		t.Fatalf("conj = %s, want 1-2i", a.Conj())
	}
	if !a.Abs2().Equal(NewRat(5, 1)) {
		t.Fatalf("|1+2i|^2 = %s, want 5", a.Abs2())
	}
	if !b.Abs2().Equal(NewRat(25, 1)) {
		t.Fatalf("|3-4i|^2 = %s, want 25", b.Abs2())
	}

	// Fractional division check: (1+i)/(1-i) = i
	onePlusI := NewComplexRat(NewRat(1, 1), NewRat(1, 1))
	oneMinusI := NewComplexRat(NewRat(1, 1), NewRat(-1, 1))
	q2, err := onePlusI.Div(oneMinusI)
	if err != nil || !q2.Equal(NewComplexRat(NewRat(0, 1), NewRat(1, 1))) {
		t.Fatalf("(1+i)/(1-i) = %s, %v; want i", q2, err)
	}

	// Division by zero
	zero := NewComplexRat(NewRat(0, 1), NewRat(0, 1))
	if !zero.IsZero() {
		t.Fatal("expected zero.IsZero() == true")
	}
	if zero.String() != "0" {
		t.Fatalf("zero.String() = %q, want %q", zero.String(), "0")
	}
	if _, err := a.Div(zero); !errors.Is(err, errDivByZero) {
		t.Fatalf("expected errDivByZero, got %v", err)
	}

	// PowInt
	iUnit := NewComplexRat(NewRat(0, 1), NewRat(1, 1))
	p4, err := iUnit.PowInt(4)
	if err != nil || !p4.Equal(NewComplexRat(NewRat(1, 1), NewRat(0, 1))) {
		t.Fatalf("i^4 = %s, %v; want 1", p4, err)
	}
	pNeg1, err := iUnit.PowInt(-1)
	if err != nil || !pNeg1.Equal(iUnit.Neg()) {
		t.Fatalf("i^-1 = %s, %v; want -i", pNeg1, err)
	}
	p0, err := zero.PowInt(0)
	if err != nil || !p0.Equal(NewComplexRat(NewRat(1, 1), NewRat(0, 1))) {
		t.Fatalf("0^0 = %s, %v; want 1", p0, err)
	}
	if _, err := zero.PowInt(-2); !errors.Is(err, errDivByZero) {
		t.Fatalf("expected errDivByZero for 0^-2, got %v", err)
	}
	pNeg2, err := a.PowInt(-2)
	if err != nil {
		t.Fatalf("a^-2 failed: %v", err)
	}
	a2, err := a.PowInt(2)
	if err != nil {
		t.Fatalf("a^2 failed: %v", err)
	}
	if !pNeg2.Mul(a2).Equal(NewComplexRat(NewRat(1, 1), NewRat(0, 1))) {
		t.Fatalf("a^-2 * a^2 != 1")
	}

	// Nil receiver safety
	var nilC *ComplexRat
	if !nilC.IsZero() || nilC.String() != "0" {
		t.Fatalf("nil ComplexRat should behave as 0")
	}
	if b.String() != "3-4i" {
		t.Fatalf("b.String() = %q, want %q", b.String(), "3-4i")
	}
	if iUnit.String() != "1i" {
		t.Fatalf("iUnit.String() = %q, want %q", iUnit.String(), "1i")
	}
}

func TestIVAtanExtremesAndIdentities(t *testing.T) {
	prec := uint(128)
	points := []float64{
		0, 1, -1,
		0.1, -0.1,
		0.26, 0.27, 0.28,
		0.5, -0.5,
		1.0 / math.Sqrt(3), -1.0 / math.Sqrt(3),
		0.999999, 1.000001, -0.999999, -1.000001,
		2, -2, 3.7, 3.8, -10, 10,
		1e-12, -1e-12, 1e-20,
		1e10, -1e10,
	}
	pi := IVConstPi(prec + 32).RoundTo(prec)
	halfPi := pi.Mul(NewIntervalFromRat(NewRat(1, 2), prec))
	negHalfPiLo := newLo(prec).Neg(halfPi.Hi)

	for _, x := range points {
		iv := mustIVFloat(t, x, prec)
		got, err := IVAtan(iv)
		if err != nil {
			t.Fatalf("IVAtan(%g): %v", x, err)
		}
		want := math.Atan(x)
		assertIVMatchesFloat(t, got, want, "IVAtan")
		if got.Lo.Cmp(negHalfPiLo) < 0 || got.Hi.Cmp(halfPi.Hi) > 0 {
			t.Fatalf("IVAtan(%g) = %s exceeds [-pi/2, pi/2]", x, got)
		}
		if got.Width() > 1e-30 {
			t.Fatalf("IVAtan(%g) unexpectedly wide: %s (width=%g)", x, got, got.Width())
		}
	}

	// Strict relative precision near 0 (1e-12): width must be tiny relative to 1e-12.
	tiny, err := IVAtan(NewIntervalFromRat(NewRat(1, 1_000_000_000_000), prec))
	if err != nil {
		t.Fatal(err)
	}
	if tiny.Width() > 1e-40 {
		t.Fatalf("IVAtan(1e-12) width too large: %g", tiny.Width())
	}

	// Exact algebraic identity: atan(1/2) + atan(1/3) = pi/4
	aHalf, err := IVAtan(NewIntervalFromRat(NewRat(1, 2), prec))
	if err != nil {
		t.Fatal(err)
	}
	aThird, err := IVAtan(NewIntervalFromRat(NewRat(1, 3), prec))
	if err != nil {
		t.Fatal(err)
	}
	quarterPi := IVConstPi(prec).Mul(NewIntervalFromRat(NewRat(1, 4), prec))
	sum := aHalf.Add(aThird)
	if _, ok := sum.Intersect(quarterPi); !ok {
		t.Fatalf("atan(1/2)+atan(1/3) = %s disjoint from pi/4 = %s", sum, quarterPi)
	}

	// atan(1) overlaps pi/4 tightly.
	aOne, err := IVAtan(NewIntervalFromInt(NewInt(1), prec))
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := aOne.Intersect(quarterPi); !ok {
		t.Fatalf("atan(1) = %s disjoint from pi/4 = %s", aOne, quarterPi)
	}
	assertIVEnclosesDec(t, aOne,
		"0.7853981633974483096156608458198757210492",
		"0.7853981633974483096156608458198757210493",
		"IVAtan(1)")
	assertIVEnclosesDec(t, aHalf,
		"0.4636476090008061162142562314612144020285",
		"0.4636476090008061162142562314612144020286",
		"IVAtan(0.5)")
	aTen, err := IVAtan(NewIntervalFromInt(NewInt(10), prec))
	if err != nil {
		t.Fatal(err)
	}
	assertIVEnclosesDec(t, aTen,
		"1.4711276743037345918528755717617308518553",
		"1.4711276743037345918528755717617308518554",
		"IVAtan(10)")

	// Inf endpoints
	infIV, err := NewIntervalFromFloatExact(math.Inf(1), prec)
	if err != nil {
		t.Fatal(err)
	}
	gotInf, err := IVAtan(infIV)
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := gotInf.Intersect(halfPi); !ok {
		t.Fatalf("IVAtan(+Inf) = %s disjoint from pi/2 = %s", gotInf, halfPi)
	}

	// Wide interval [-1e10, 1e10]
	wide, err := NewIntervalFromEndpoints(big.NewRat(-10_000_000_000, 1), big.NewRat(10_000_000_000, 1), prec)
	if err != nil {
		t.Fatal(err)
	}
	gotWide, err := IVAtan(wide)
	if err != nil {
		t.Fatal(err)
	}
	for _, sample := range []float64{-1e10, -1, 0, 1, 1e10} {
		assertIVMatchesFloat(t, gotWide, math.Atan(sample), "IVAtan(wide)")
	}
}

func TestIVAtan2QuadrantsAndBoxes(t *testing.T) {
	prec := uint(128)
	// Point tests across all quadrants, axes, and extremes.
	cases := [][2]float64{
		{1, 1},     // Q1: pi/4
		{1, -1},    // Q2: 3*pi/4
		{-1, -1},   // Q3: -3*pi/4
		{-1, 1},    // Q4: -pi/4
		{0, 1},     // +x: 0
		{0, 1e10},  // +x extreme: 0
		{1, 0},     // +y: pi/2
		{1e10, 0},  // +y extreme: pi/2
		{0, -1},    // -x: pi
		{0, -1e10}, // -x extreme: pi
		{-1, 0},    // -y: -pi/2
		{-1e10, 0}, // -y extreme: -pi/2
		{1e-12, 1},
		{-1e-12, 1},
		{1e-12, -1},
		{-1e-12, -1},
		{1e10, 1},
		{-1e10, -1},
		{1, 1e10},
		{-1, -1e10},
	}
	for _, tc := range cases {
		yv := mustIVFloat(t, tc[0], prec)
		xv := mustIVFloat(t, tc[1], prec)
		got, err := IVAtan2(yv, xv)
		if err != nil {
			t.Fatalf("IVAtan2(%g, %g): %v", tc[0], tc[1], err)
		}
		want := math.Atan2(tc[0], tc[1])
		assertIVMatchesFloat(t, got, want, "IVAtan2")
		if got.Width() > 1e-30 {
			t.Fatalf("IVAtan2(%g, %g) too wide: %g", tc[0], tc[1], got.Width())
		}
	}

	// Origin (0, 0) must return domain error.
	z := NewIntervalFromInt(NewInt(0), prec)
	if _, err := IVAtan2(z, z); !errors.Is(err, errIntervalDomain) {
		t.Fatalf("expected errIntervalDomain for atan2(0, 0), got %v", err)
	}

	// Box tests verifying containment across boundaries and branch cuts.
	boxes := []struct {
		yLo, yHi float64
		xLo, xHi float64
	}{
		{0, 1, 0, 1},     // Q1 touching origin
		{0, 2, -3, 0},    // Q2 touching origin & -x axis
		{-2, 0, -3, 0},   // Q3 touching origin & -x axis
		{-2, 0, 0, 3},    // Q4 touching origin
		{-1, 1, 0, 2},    // Right half-plane touching y-axis
		{-1, 1, -2, -1},  // Straddles -x branch cut
		{-1, 1, -1, 1},   // Contains origin
		{0, 1, -1, 1},    // Upper half straddling y-axis
		{-1, 0, -1, 1},   // Lower half straddling y-axis
		{1, 2, -3, -1},   // Strictly Q2
		{-2, -1, -3, -1}, // Strictly Q3
	}
	for _, b := range boxes {
		yIV, _ := NewInterval(big.NewFloat(b.yLo), big.NewFloat(b.yHi), prec)
		xIV, _ := NewInterval(big.NewFloat(b.xLo), big.NewFloat(b.xHi), prec)
		got, err := IVAtan2(yIV, xIV)
		if err != nil {
			t.Fatalf("IVAtan2(box %+v): %v", b, err)
		}
		for i := 0; i <= 4; i++ {
			for j := 0; j <= 4; j++ {
				yv := b.yLo + float64(i)*(b.yHi-b.yLo)/4
				xv := b.xLo + float64(j)*(b.xHi-b.xLo)/4
				if yv == 0 && xv == 0 {
					continue
				}
				assertIVMatchesFloat(t, got, math.Atan2(yv, xv), "IVAtan2(box)")
			}
		}
	}

	// Non-finite input produces sound [-pi, pi].
	infPos := mustIVFloat(t, math.Inf(1), prec)
	gotInf, err := IVAtan2(mustIVFloat(t, 1, prec), infPos)
	if err != nil {
		t.Fatal(err)
	}
	assertIVMatchesFloat(t, gotInf, 0, "IVAtan2(1, +Inf)")
}

func TestIVTanhExtremesAndIdentities(t *testing.T) {
	prec := uint(128)
	points := []float64{
		0, 1, -1,
		0.49, 0.5, 0.51, -0.49, -0.5, -0.51,
		2, -2, 10, -10, 50, -50,
		1e-12, -1e-12, 1e-20, -1e-20,
		1e10, -1e10,
	}
	negOne := newLo(prec).SetFloat64(-1)
	posOne := newHi(prec).SetFloat64(1)

	for _, x := range points {
		iv := mustIVFloat(t, x, prec)
		got, err := IVTanh(iv)
		if err != nil {
			t.Fatalf("IVTanh(%g): %v", x, err)
		}
		want := math.Tanh(x)
		assertIVMatchesFloat(t, got, want, "IVTanh")
		if got.Lo.Cmp(negOne) < 0 || got.Hi.Cmp(posOne) > 0 {
			t.Fatalf("IVTanh(%g) = %s exceeds [-1, 1]", x, got)
		}
		if got.Width() > 1e-30 {
			t.Fatalf("IVTanh(%g) too wide: %g", x, got.Width())
		}
	}

	// Cancellation-free relative accuracy at 1e-12.
	tiny, err := IVTanh(NewIntervalFromRat(NewRat(1, 1_000_000_000_000), prec))
	if err != nil {
		t.Fatal(err)
	}
	if tiny.Width() > 1e-40 {
		t.Fatalf("IVTanh(1e-12) width too large: %g", tiny.Width())
	}

	// Double-angle identity: tanh(2x) = 2*tanh(x) / (1 + tanh(x)^2).
	x := NewIntervalFromRat(NewRat(3, 10), prec)
	tx, err := IVTanh(x)
	if err != nil {
		t.Fatal(err)
	}
	t2x, err := IVTanh(NewIntervalFromRat(NewRat(6, 10), prec))
	if err != nil {
		t.Fatal(err)
	}
	two := NewIntervalFromInt(NewInt(2), prec)
	one := NewIntervalFromInt(NewInt(1), prec)
	tx2, err := tx.PowInt(2)
	if err != nil {
		t.Fatal(err)
	}
	rhs, err := two.Mul(tx).Div(one.Add(tx2))
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := t2x.Intersect(rhs); !ok {
		t.Fatalf("tanh(0.6) = %s disjoint from double-angle rhs = %s", t2x, rhs)
	}

	// Inf endpoints.
	for _, sign := range []float64{-1, 1} {
		infIV := mustIVFloat(t, math.Inf(int(sign)), prec)
		got, err := IVTanh(infIV)
		if err != nil {
			t.Fatal(err)
		}
		assertIVMatchesFloat(t, got, sign, "IVTanh(Inf)")
	}

	// 40-digit reference enclosures.
	th1, err := IVTanh(NewIntervalFromInt(NewInt(1), prec))
	if err != nil {
		t.Fatal(err)
	}
	assertIVEnclosesDec(t, th1,
		"0.7615941559557648881194582826047935904127",
		"0.7615941559557648881194582826047935904128",
		"IVTanh(1)")
	thHalf, err := IVTanh(NewIntervalFromRat(NewRat(1, 2), prec))
	if err != nil {
		t.Fatal(err)
	}
	assertIVEnclosesDec(t, thHalf,
		"0.4621171572600097585023184836436725487302",
		"0.4621171572600097585023184836436725487303",
		"IVTanh(0.5)")
}

func TestComplexIVContainment(t *testing.T) {
	prec := uint(128)
	a := NewComplexIV(NewIntervalFromInt(NewInt(1), prec), NewIntervalFromInt(NewInt(2), prec))
	b := NewComplexIV(NewIntervalFromInt(NewInt(3), prec), NewIntervalFromInt(NewInt(-4), prec))

	prod := a.Mul(b)
	assertIVContainsRat(t, prod.Re, NewRat(11, 1), "prod.Re")
	assertIVContainsRat(t, prod.Im, NewRat(2, 1), "prod.Im")

	quot, err := prod.Div(b)
	if err != nil {
		t.Fatalf("ComplexIV.Div: %v", err)
	}
	assertIVContainsRat(t, quot.Re, NewRat(1, 1), "quot.Re")
	assertIVContainsRat(t, quot.Im, NewRat(2, 1), "quot.Im")

	// Zero-containing divisor must error.
	boxZero := NewComplexIV(
		mustIVFloat(t, -1, prec).Hull(mustIVFloat(t, 1, prec)),
		mustIVFloat(t, -1, prec).Hull(mustIVFloat(t, 1, prec)),
	)
	if !boxZero.ContainsZero() || boxZero.IsZero() {
		t.Fatalf("boxZero flags wrong: ContainsZero=%v, IsZero=%v", boxZero.ContainsZero(), boxZero.IsZero())
	}
	if _, err := a.Div(boxZero); !errors.Is(err, errIntervalDivZero) {
		t.Fatalf("expected errIntervalDivZero, got %v", err)
	}

	// Abs2, Abs, Conj, Arg
	absB, err := b.Abs()
	if err != nil {
		t.Fatal(err)
	}
	assertIVContainsRat(t, absB, NewRat(5, 1), "|3-4i|")
	if !b.Conj().Re.ContainsRat(NewRat(3, 1)) || !b.Conj().Im.ContainsRat(NewRat(4, 1)) {
		t.Fatalf("b.Conj() = %s wrong", b.Conj())
	}

	argB, err := b.Arg()
	if err != nil {
		t.Fatal(err)
	}
	assertIVMatchesFloat(t, argB, math.Atan2(-4, 3), "arg(3-4i)")
	assertIVEnclosesDec(t, argB,
		"-0.9272952180016122324285124629224288040571",
		"-0.9272952180016122324285124629224288040570",
		"arg(3-4i)")

	// Euler's identity: exp(i*pi) = -1 + 0i
	pi := IVConstPi(prec)
	iPi := NewComplexIV(NewIntervalFromInt(NewInt(0), prec), pi)
	euler, err := iPi.Exp()
	if err != nil {
		t.Fatalf("ComplexIV.Exp(i*pi): %v", err)
	}
	assertIVContainsRat(t, euler.Re, NewRat(-1, 1), "exp(i*pi).Re")
	assertIVContainsRat(t, euler.Im, NewRat(0, 1), "exp(i*pi).Im")

	// General exp containment: exp(1.2 - 2.3i)
	z := NewComplexIV(mustIVFloat(t, 1.2, prec), mustIVFloat(t, -2.3, prec))
	ez, err := z.Exp()
	if err != nil {
		t.Fatal(err)
	}
	wantEZ := cmplx.Exp(complex(1.2, -2.3))
	assertIVMatchesFloat(t, ez.Re, real(wantEZ), "exp(z).Re")
	assertIVMatchesFloat(t, ez.Im, imag(wantEZ), "exp(z).Im")

	// Sqrt exact Pythagorean triples across all 4 quadrants.
	sqrtCases := []struct {
		x, y, u, v float64
	}{
		{3, 4, 2, 1},
		{-3, 4, 1, 2},
		{-3, -4, 1, -2},
		{3, -4, 2, -1},
		{-4, 0, 0, 2},
		{4, 0, 2, 0},
		{0, 0, 0, 0},
		{1, 1e-20, real(cmplx.Sqrt(complex(1, 1e-20))), imag(cmplx.Sqrt(complex(1, 1e-20)))},
		{-1, 1e-20, real(cmplx.Sqrt(complex(-1, 1e-20))), imag(cmplx.Sqrt(complex(-1, 1e-20)))},
	}
	for _, sc := range sqrtCases {
		in := NewComplexIV(mustIVFloat(t, sc.x, prec), mustIVFloat(t, sc.y, prec))
		got, err := in.Sqrt()
		if err != nil {
			t.Fatalf("ComplexIV.Sqrt(%g+%gi): %v", sc.x, sc.y, err)
		}
		assertIVMatchesFloat(t, got.Re, sc.u, "sqrt.Re")
		assertIVMatchesFloat(t, got.Im, sc.v, "sqrt.Im")
	}

	// Sqrt of wide boxes (including branch cut & imaginary axis crossing).
	sqrtBoxes := [][4]float64{
		{-2, 2, 1, 3},   // straddles imaginary axis, upper
		{-2, 2, -3, -1}, // straddles imaginary axis, lower
		{-4, -1, -1, 1}, // crosses negative real branch cut
		{-1, 2, -1, 1},  // contains origin
		{0, 2, -1, 1},   // right half touching y-axis
		{-4, 4, 0, 0},   // segment on real axis
	}
	for _, bx := range sqrtBoxes {
		reIV, _ := NewInterval(big.NewFloat(bx[0]), big.NewFloat(bx[1]), prec)
		imIV, _ := NewInterval(big.NewFloat(bx[2]), big.NewFloat(bx[3]), prec)
		got, err := NewComplexIV(reIV, imIV).Sqrt()
		if err != nil {
			t.Fatalf("Sqrt(box %v): %v", bx, err)
		}
		for i := 0; i <= 4; i++ {
			for j := 0; j <= 4; j++ {
				xv := bx[0] + float64(i)*(bx[1]-bx[0])/4
				yv := bx[2] + float64(j)*(bx[3]-bx[2])/4
				w := cmplx.Sqrt(complex(xv, yv))
				assertIVMatchesFloat(t, got.Re, real(w), "sqrt(box).Re")
				assertIVMatchesFloat(t, got.Im, imag(w), "sqrt(box).Im")
			}
		}
	}

	// PowInt & Pow (i^i = e^(-pi/2))
	iIV := NewComplexIV(NewIntervalFromInt(NewInt(0), prec), NewIntervalFromInt(NewInt(1), prec))
	ii, err := iIV.Pow(iIV)
	if err != nil {
		t.Fatalf("i^i failed: %v", err)
	}
	wantII := cmplx.Pow(1i, 1i)
	assertIVMatchesFloat(t, ii.Re, real(wantII), "i^i.Re")
	assertIVMatchesFloat(t, ii.Im, imag(wantII), "i^i.Im")

	p3, err := a.PowInt(3)
	if err != nil {
		t.Fatal(err)
	}
	// (1+2i)^3 = -11 - 2i
	assertIVContainsRat(t, p3.Re, NewRat(-11, 1), "(1+2i)^3.Re")
	assertIVContainsRat(t, p3.Im, NewRat(-2, 1), "(1+2i)^3.Im")

	// CmpEq (TriBool)
	if a.CmpEq(a) != TriTrue {
		t.Fatalf("expected TriTrue for identical point ComplexIV")
	}
	if a.CmpEq(b) != TriFalse {
		t.Fatalf("expected TriFalse for disjoint ComplexIV")
	}
	if a.CmpEq(boxZero.Add(a)) != TriUnknown {
		t.Fatalf("expected TriUnknown for overlapping non-point ComplexIV")
	}
}

func TestComplexFloatOps(t *testing.T) {
	a := NewComplexFloat(1, 2)
	b := NewComplexFloat(3, -4)

	prod := a.Mul(b)
	if !prod.Equal(NewComplexFloat(11, 2)) {
		t.Fatalf("prod = %s, want 11+2i", prod)
	}
	quot, err := prod.Div(b)
	if err != nil || math.Abs(quot.Re-1) > 1e-12 || math.Abs(quot.Im-2) > 1e-12 {
		t.Fatalf("quot = %s, %v; want 1+2i", quot, err)
	}
	if _, err := a.Div(NewComplexFloat(0, 0)); !errors.Is(err, errDivByZero) {
		t.Fatalf("expected errDivByZero, got %v", err)
	}
	if math.Abs(b.Abs()-5) > 1e-12 || b.Abs2() != 25 {
		t.Fatalf("b.Abs()=%g, b.Abs2()=%g", b.Abs(), b.Abs2())
	}
	if math.Abs(b.Arg()-math.Atan2(-4, 3)) > 1e-15 {
		t.Fatalf("b.Arg()=%g mismatch", b.Arg())
	}
	if e := a.Exp(); cmplx.Abs(complex(e.Re, e.Im)-cmplx.Exp(1+2i)) > 1e-12 {
		t.Fatalf("a.Exp()=%s mismatch", e)
	}
	if s := b.Sqrt(); math.Abs(s.Re-2) > 1e-12 || math.Abs(s.Im+1) > 1e-12 {
		t.Fatalf("b.Sqrt()=%s, want 2-i", s)
	}
	p3, err := a.PowInt(3)
	if err != nil || math.Abs(p3.Re+11) > 1e-12 || math.Abs(p3.Im+2) > 1e-12 {
		t.Fatalf("a.PowInt(3)=%s, %v; want -11-2i", p3, err)
	}
	if p0, err := NewComplexFloat(0, 0).PowInt(0); err != nil || !p0.Equal(NewComplexFloat(1, 0)) {
		t.Fatalf("0^0 = %s, %v", p0, err)
	}
	if _, err := NewComplexFloat(0, 0).PowInt(-1); !errors.Is(err, errDivByZero) {
		t.Fatalf("expected errDivByZero for 0^-1, got %v", err)
	}
	if b.Conj() != NewComplexFloat(3, 4) {
		t.Fatalf("b.Conj()=%s", b.Conj())
	}
	if !NewComplexFloat(0, 0).IsZero() || b.IsZero() {
		t.Fatal("IsZero failed")
	}
	if pw := NewComplexFloat(0, 1).Pow(NewComplexFloat(0, 1)); cmplx.Abs(complex(pw.Re, pw.Im)-cmplx.Pow(1i, 1i)) > 1e-12 {
		t.Fatalf("i^i = %s mismatch", pw)
	}
	if prod.String() != "11+2i" || b.String() != "3-4i" {
		t.Fatalf("String() mismatch: %q, %q", prod.String(), b.String())
	}
}

package num

import (
	"errors"
	"math"
	"math/big"
	"testing"
)

func TestIntBasicsAndDivMod(t *testing.T) {
	a, err := IntFromString("0x1_00")
	if err != nil || a.String() != "256" {
		t.Fatalf("hex parse failed: %v, %v", a, err)
	}
	b, err := IntFromString("-0b1010_0101")
	if err != nil || b.String() != "-165" {
		t.Fatalf("bin parse failed: %v, %v", b, err)
	}
	o, err := IntFromString("0o755")
	if err != nil || o.String() != "493" {
		t.Fatalf("oct parse failed: %v, %v", o, err)
	}
	if _, err := IntFromString("0x"); err == nil {
		t.Fatal("expected error for empty hex literal")
	}
	if _, err := IntFromString(""); err == nil {
		t.Fatal("expected error for empty literal")
	}

	// Verify Quo/Rem and FloorDiv/Mod identities across all sign combinations.
	vals := []int64{-17, -7, -1, 0, 1, 7, 17}
	for _, x := range vals {
		for _, y := range vals {
			ix, iy := NewInt(x), NewInt(y)
			if y == 0 {
				if _, err := ix.Quo(iy); err == nil {
					t.Fatal("expected div by zero on Quo")
				}
				if _, err := ix.FloorDiv(iy); err == nil {
					t.Fatal("expected div by zero on FloorDiv")
				}
				if _, err := ix.Mod(iy); err == nil {
					t.Fatal("expected div by zero on Mod")
				}
				continue
			}
			q, err := ix.Quo(iy)
			if err != nil {
				t.Fatal(err)
			}
			r, err := ix.Rem(iy)
			if err != nil {
				t.Fatal(err)
			}
			if !q.Mul(iy).Add(r).Equal(ix) {
				t.Fatalf("Quo/Rem identity failed for %d, %d", x, y)
			}
			fq, err := ix.FloorDiv(iy)
			if err != nil {
				t.Fatal(err)
			}
			fm, err := ix.Mod(iy)
			if err != nil {
				t.Fatal(err)
			}
			if !fq.Mul(iy).Add(fm).Equal(ix) {
				t.Fatalf("FloorDiv/Mod identity failed for %d, %d", x, y)
			}
			if y > 0 && (fm.Sign() < 0 || fm.Cmp(iy) >= 0) {
				t.Fatalf("Mod(%d, %d) = %s out of [0, %d)", x, y, fm, y)
			}
			if y < 0 && (fm.Sign() > 0 || fm.Cmp(iy) <= 0) {
				t.Fatalf("Mod(%d, %d) = %s out of (%d, 0]", x, y, fm, y)
			}
		}
	}

	// ILog2
	if lg, err := NewInt(1).ILog2(); err != nil || lg != 0 {
		t.Fatalf("ilog2(1) got %d, %v", lg, err)
	}
	if lg, err := NewInt(1024).ILog2(); err != nil || lg != 10 {
		t.Fatalf("ilog2(1024) got %d, %v", lg, err)
	}
	if lg, err := NewInt(1023).ILog2(); err != nil || lg != 9 {
		t.Fatalf("ilog2(1023) got %d, %v", lg, err)
	}
	if _, err := NewInt(0).ILog2(); err == nil {
		t.Fatal("expected error for ilog2(0)")
	}

	// ToInt64 overflow check
	bigNum := NewInt(math.MaxInt64).Add(NewInt(1))
	if _, err := bigNum.ToInt64(); err == nil {
		t.Fatal("expected overflow error on ToInt64")
	}
	if v, err := NewInt(math.MinInt64).ToInt64(); err != nil || v != math.MinInt64 {
		t.Fatalf("MinInt64 failed: %d, %v", v, err)
	}

	// Pow
	p, err := NewInt(2).Pow(NewInt(100))
	if err != nil || p.V.BitLen() != 101 {
		t.Fatalf("2^100 failed: %v, %v", p, err)
	}
	if _, err := NewInt(2).Pow(NewInt(-1)); err == nil {
		t.Fatal("expected error on negative exponent")
	}
}

func TestXGCDModInvPowMod(t *testing.T) {
	pairs := [][2]int64{
		{0, 0}, {0, 5}, {0, -5}, {5, 0}, {-5, 0},
		{240, 46}, {-240, 46}, {240, -46}, {-240, -46},
		{17, 3120}, {101, 1000000007},
	}
	for _, pr := range pairs {
		a, b := NewInt(pr[0]), NewInt(pr[1])
		g, x, y := a.XGCD(b)
		if g.Sign() < 0 {
			t.Fatalf("negative gcd for (%d,%d): %s", pr[0], pr[1], g)
		}
		if !g.Equal(a.GCD(b)) {
			t.Fatalf("XGCD g != GCD for (%d,%d)", pr[0], pr[1])
		}
		lhs := a.Mul(x).Add(b.Mul(y))
		if !lhs.Equal(g) {
			t.Fatalf("Bezout failed: %d*%s + %d*%s = %s != %s", pr[0], x, pr[1], y, lhs, g)
		}
	}

	// ModInv
	inv, err := NewInt(17).ModInv(NewInt(3120))
	if err != nil {
		t.Fatal(err)
	}
	check, err := NewInt(17).Mul(inv).Mod(NewInt(3120))
	if err != nil || !check.Equal(NewInt(1)) {
		t.Fatalf("mod_inv check failed: %s", check)
	}
	if _, err := NewInt(6).ModInv(NewInt(9)); err == nil {
		t.Fatal("expected error when gcd != 1")
	}
	if _, err := NewInt(3).ModInv(NewInt(0)); err == nil {
		t.Fatal("expected error for modulus 0")
	}

	// PowMod including negative exponent & large modulus
	pm, err := NewInt(2).PowMod(NewInt(1000000006), NewInt(1000000007))
	if err != nil || !pm.Equal(NewInt(1)) {
		t.Fatalf("Fermat little theorem failed: %s, %v", pm, err)
	}
	pmNeg, err := NewInt(3).PowMod(NewInt(-2), NewInt(11))
	if err != nil {
		t.Fatal(err)
	}
	// 3^2 = 9, 9*5 = 45 == 1 mod 11
	if !pmNeg.Equal(NewInt(5)) {
		t.Fatalf("3^-2 mod 11 expected 5, got %s", pmNeg)
	}
}

func TestExactRatArithmetic(t *testing.T) {
	// Exact 0.1 + 0.2 == 0.3
	r1, err := ParseDec("0.1")
	if err != nil {
		t.Fatal(err)
	}
	r2, err := ParseDec("0.2")
	if err != nil {
		t.Fatal(err)
	}
	r3, err := ParseDec("0.3")
	if err != nil {
		t.Fatal(err)
	}
	if !r1.Add(r2).Equal(r3) {
		t.Fatalf("0.1 + 0.2 = %s != %s", r1.Add(r2), r3)
	}
	if r1.Add(r2).String() != "3/10" {
		t.Fatalf("expected canonical 3/10, got %s", r1.Add(r2))
	}

	// Scientific notation & negative
	sci, err := ParseDec("-2.5e-3")
	if err != nil || sci.String() != "-1/400" {
		t.Fatalf("ParseDec scientific failed: %v, %v", sci, err)
	}
	// RatFromString fraction
	fr, err := RatFromString("-6 / 9")
	if err != nil || fr.String() != "-2/3" {
		t.Fatalf("fraction normalize failed: %v, %v", fr, err)
	}
	// Floor / Ceil
	if !fr.Floor().Equal(NewInt(-1)) || !fr.Ceil().Equal(NewInt(0)) {
		t.Fatalf("floor/ceil of -2/3 wrong: %s, %s", fr.Floor(), fr.Ceil())
	}
	posFr := NewRat(7, 3)
	if !posFr.Floor().Equal(NewInt(2)) || !posFr.Ceil().Equal(NewInt(3)) {
		t.Fatalf("floor/ceil of 7/3 wrong: %s, %s", posFr.Floor(), posFr.Ceil())
	}
	// FromFloat64Exact exposes IEEE-754 0.1 imprecision
	ieee01, err := FromFloat64Exact(0.1)
	if err != nil {
		t.Fatal(err)
	}
	if ieee01.Equal(r1) {
		t.Fatal("IEEE-754 0.1 should NOT equal exact 1/10")
	}
	if _, err := FromFloat64Exact(math.NaN()); err == nil {
		t.Fatal("expected error for NaN")
	}
	if _, err := FromFloat64Exact(math.Inf(1)); err == nil {
		t.Fatal("expected error for +Inf")
	}
	// PowInt
	pi, err := NewRat(2, 3).PowInt(-3)
	if err != nil || pi.String() != "27/8" {
		t.Fatalf("(2/3)^-3 failed: %v, %v", pi, err)
	}
	if _, err := NewRat(0, 1).PowInt(-1); err == nil {
		t.Fatal("expected div by zero for 0^-1")
	}
}

func TestPrimalityHonestyAndCerts(t *testing.T) {
	// Small & Carmichael numbers
	for _, c := range []int64{-7, 0, 1, 4, 9, 15, 561, 1105, 1729, 2465, 2821, 6601} {
		st, _ := IsPrime(NewInt(c))
		if st != Composite {
			t.Fatalf("%d misclassified as %s", c, st)
		}
	}
	// Famous strong pseudoprime to first 12 bases > 2^64 (wait: 3317044064679887385961981 > 2^64)
	// Below 2^64: 2^61 - 1 = 2305843009213693951 is Mersenne prime M61
	m61 := NewInt(1).V.Lsh(big.NewInt(1), 61)
	m61.Sub(m61, big.NewInt(1))
	st, cert := IsPrime(&Int{V: m61})
	if st != ProvedPrime || cert.Kind != "det_mr" {
		t.Fatalf("M61 expected ProvedPrime det_mr, got %s (%s)", st, cert.Kind)
	}
	if err := VerifyPrimeCert(cert); err != nil {
		t.Fatalf("valid M61 det_mr cert rejected: %v", err)
	}

	// Strong pseudoprime to bases {2..37} is > 2^64, so check a 64-bit composite close to 2^64:
	comp64 := NewIntFromUint64(18446744073709551615) // 2^64 - 1
	stC, _ := IsPrime(comp64)
	if stC != Composite {
		t.Fatalf("2^64-1 expected Composite, got %s", stC)
	}

	// >= 2^64 prime: M89 = 2^89 - 1 must be ProbabilisticPrime (BPSW), NEVER ProvedPrime!
	m89 := new(big.Int).Lsh(big.NewInt(1), 89)
	m89.Sub(m89, big.NewInt(1))
	st89, cert89 := IsPrime(&Int{V: m89})
	if st89 != ProbabilisticPrime {
		t.Fatalf("M89 >= 2^64 MUST be ProbabilisticPrime, got %s", st89)
	}
	if cert89.Kind != "bpsw" {
		t.Fatalf("M89 cert kind expected bpsw, got %s", cert89.Kind)
	}
	if err := VerifyPrimeCert(cert89); err == nil {
		t.Fatal("VerifyPrimeCert MUST reject BPSW certificate")
	}
	// Forged det_mr for M89 >= 2^64 must also be rejected!
	forgedDetMR := PrimeCert{N: m89.String(), Kind: "det_mr", Status: ProvedPrime}
	if err := VerifyPrimeCert(forgedDetMR); err == nil {
		t.Fatal("VerifyPrimeCert MUST reject det_mr for n >= 2^64")
	}

	// >= 2^64 composite: M89 + 2 or M89 * 3
	comp89 := new(big.Int).Mul(m89, m61)
	if st, _ := IsPrime(&Int{V: comp89}); st != Composite {
		t.Fatalf("M89*M61 expected Composite, got %s", st)
	}
	// Square of large prime (tests square check / BPSW)
	sq89 := new(big.Int).Mul(m89, m89)
	if st, _ := IsPrime(&Int{V: sq89}); st != Composite {
		t.Fatalf("M89^2 expected Composite, got %s", st)
	}

	// Pratt certificates: valid cases
	prattPrimes := []*Int{
		NewInt(2), NewInt(3), NewInt(5), NewInt(17),
		NewInt(1009), NewInt(65537), NewInt(2147483647), // M31
		NewInt(1000000007),
		{V: m61},
	}
	for _, p := range prattPrimes {
		pc, err := GeneratePrattCert(p)
		if err != nil {
			t.Fatalf("GeneratePrattCert(%s) failed: %v", p, err)
		}
		if err := VerifyPrimeCert(pc); err != nil {
			t.Fatalf("VerifyPrimeCert(%s) failed: %v", p, err)
		}
	}

	// GeneratePrattCert must reject composite
	if _, err := GeneratePrattCert(NewInt(561)); err == nil {
		t.Fatal("expected GeneratePrattCert to reject Carmichael 561")
	}

	// Tampered Pratt cert tests
	pc, err := GeneratePrattCert(NewInt(1009))
	if err != nil {
		t.Fatal(err)
	}
	// 1. Tamper base
	badBase := pc
	badBase.Base = "2"
	if err := VerifyPrimeCert(badBase); err == nil {
		t.Fatal("tampered Pratt base should fail verification")
	}
	// 2. Drop a factor
	badDrop := pc
	badDrop.Factors = pc.Factors[:len(pc.Factors)-1]
	if err := VerifyPrimeCert(badDrop); err == nil {
		t.Fatal("dropped Pratt factor should fail verification")
	}
	// 3. Remove nested cert for factor > 3
	badNoSub := PrimeCert{
		N:       pc.N,
		Kind:    pc.Kind,
		Status:  pc.Status,
		Base:    pc.Base,
		Factors: make([]PrimeFactorCert, len(pc.Factors)),
	}
	copy(badNoSub.Factors, pc.Factors)
	badNoSub.Factors[len(badNoSub.Factors)-1].Cert = nil
	if err := VerifyPrimeCert(badNoSub); err == nil {
		t.Fatal("Pratt cert missing nested cert for factor > 3 should fail")
	}
	// 4. Non-canonical leading zero
	badZero := pc
	badZero.N = "01009"
	if err := VerifyPrimeCert(badZero); err == nil {
		t.Fatal("non-canonical N should fail verification")
	}

	// Pocklington certificate: n = 1009, n-1 = 1008 = 16 * 9 * 7; take F = 16 * 3 = 48 (48^2 = 2304 > 1009!)
	pock := PrimeCert{
		N:      "1009",
		Kind:   "pocklington",
		Status: ProvedPrime,
		Base:   "11",
		Factors: []PrimeFactorCert{
			{Prime: "2", Exp: 4},
			{Prime: "3", Exp: 1},
		},
	}
	if err := VerifyPrimeCert(pock); err != nil {
		t.Fatalf("valid Pocklington cert rejected: %v", err)
	}
	// Tampered Pocklington with F^2 <= n (F = 16, 256 <= 1009)
	badPock := pock
	badPock.Factors = []PrimeFactorCert{{Prime: "2", Exp: 4}}
	if err := VerifyPrimeCert(badPock); err == nil {
		t.Fatal("Pocklington with F^2 <= n should fail")
	}
}

func TestPrimeGaps(t *testing.T) {
	res, err := PrimeGaps(NewInt(1), NewInt(100))
	if err != nil {
		t.Fatal(err)
	}
	if res.Count != 25 || res.MaxGap != 8 || !res.GapStart.Equal(NewInt(89)) || !res.GapEnd.Equal(NewInt(97)) {
		t.Fatalf("PrimeGaps(1,100) wrong: %+v", res)
	}
	// Test arbitrary-precision fallback path (> 10^7)
	res2, err := PrimeGaps(NewInt(10_000_000), NewInt(10_000_200))
	if err != nil {
		t.Fatal(err)
	}
	if res2.Count == 0 || res2.MaxGap <= 0 {
		t.Fatalf("PrimeGaps fallback returned empty: %+v", res2)
	}
}

func TestIntervalAndKleene(t *testing.T) {
	// Precision invariant: prec=0 -> 128, prec=10 -> 53.
	iv0 := NewIntervalFromInt(NewInt(1), 0)
	if iv0.Prec != DefaultPrec || iv0.Lo.Prec() != DefaultPrec || iv0.Hi.Prec() != DefaultPrec {
		t.Fatalf("prec=0 should normalize to %d, got %d", DefaultPrec, iv0.Prec)
	}
	iv10 := NewIntervalFromInt(NewInt(1), 10)
	if iv10.Prec != MinPrec {
		t.Fatalf("prec=10 should clamp to %d, got %d", MinPrec, iv10.Prec)
	}

	// Outward rounding of 1/3.
	third := NewIntervalFromRat(NewRat(1, 3), 53)
	exactThird := big.NewRat(1, 3)
	if !third.ContainsBigRat(exactThird) {
		t.Fatalf("interval for 1/3 does not contain exact 1/3: %s", third)
	}
	if third.LoFloat() >= third.HiFloat() {
		t.Fatalf("expected non-zero width for 1/3: [%g, %g]", third.LoFloat(), third.HiFloat())
	}

	// ULP enclosure.
	ulp, err := NewIntervalULP(1.0, 128)
	if err != nil {
		t.Fatal(err)
	}
	if !(ulp.LoFloat() < 1.0 && 1.0 < ulp.HiFloat()) {
		t.Fatalf("ULP enclosure failed for 1.0: %s", ulp)
	}

	// Div by zero-containing interval errors; DivExtended splits cleanly.
	a, _ := NewIntervalFromEndpoints(big.NewRat(1, 1), big.NewRat(2, 1), 128)
	b, _ := NewIntervalFromEndpoints(big.NewRat(-3, 1), big.NewRat(4, 1), 128)
	if _, err := a.Div(b); err == nil {
		t.Fatal("expected error dividing by interval containing 0")
	}
	parts := a.DivExtended(b)
	if len(parts) != 2 {
		t.Fatalf("expected 2 Kahan parts, got %d", len(parts))
	}
	// Check [-Inf, -1/3] and [1/4, +Inf].
	if !parts[0].Lo.IsInf() || !parts[0].ContainsBigRat(big.NewRat(-1, 3)) {
		t.Fatalf("bad left Kahan part: %s", parts[0])
	}
	if !parts[1].Hi.IsInf() || !parts[1].ContainsBigRat(big.NewRat(1, 4)) {
		t.Fatalf("bad right Kahan part: %s", parts[1])
	}

	// Sqrt containment: 2 in [sqrt(2)]^2.
	two := NewIntervalFromInt(NewInt(2), 128)
	s2, err := two.Sqrt()
	if err != nil {
		t.Fatal(err)
	}
	sq := s2.Mul(s2)
	if !sq.ContainsBigRat(big.NewRat(2, 1)) {
		t.Fatalf("sqrt(2)^2 = %s does not contain 2", sq)
	}

	// PowInt even straddling zero.
	strad, _ := NewIntervalFromEndpoints(big.NewRat(-3, 1), big.NewRat(2, 1), 128)
	p2, err := strad.PowInt(2)
	if err != nil || p2.Lo.Sign() != 0 || p2.Hi.Cmp(big.NewFloat(9)) != 0 {
		t.Fatalf("[-3,2]^2 expected [0,9], got %s (%v)", p2, err)
	}
	// PowInt odd negative.
	p3, err := strad.PowInt(3)
	if err != nil || p3.Lo.Cmp(big.NewFloat(-27)) != 0 || p3.Hi.Cmp(big.NewFloat(8)) != 0 {
		t.Fatalf("[-3,2]^3 expected [-27,8], got %s (%v)", p3, err)
	}

	// Kleene TriBool comparisons.
	x, _ := NewIntervalFromEndpoints(big.NewRat(0, 1), big.NewRat(2, 1), 128)
	y, _ := NewIntervalFromEndpoints(big.NewRat(1, 1), big.NewRat(3, 1), 128)
	z, _ := NewIntervalFromEndpoints(big.NewRat(4, 1), big.NewRat(5, 1), 128)
	pt1 := NewIntervalFromInt(NewInt(5), 128)
	pt2 := NewIntervalFromInt(NewInt(5), 128)

	if x.CmpLt(y) != TriUnknown || x.CmpLe(y) != TriUnknown || x.CmpEq(y) != TriUnknown || x.CmpGt(y) != TriUnknown || x.CmpGe(y) != TriUnknown {
		t.Fatal("overlapping intervals must yield TriUnknown")
	}
	if x.CmpLt(z) != TriTrue || z.CmpGt(x) != TriTrue || x.CmpEq(z) != TriFalse || z.CmpLt(x) != TriFalse {
		t.Fatal("disjoint comparison mismatch")
	}
	if pt1.CmpEq(pt2) != TriTrue || pt1.CmpLe(pt2) != TriTrue || pt1.CmpLt(pt2) != TriFalse {
		t.Fatal("point comparison mismatch")
	}
}

func TestTranscendentalContainment30Digits(t *testing.T) {
	// Verify outward containment against exact 45-digit lower/upper brackets
	// (128-bit intervals are ~1e-38 wide, far tighter than a 32-digit truncation!).
	checkEnclosed := func(name string, iv *Interval, refLoStr, refHiStr string) {
		t.Helper()
		refLo, err := ParseDec(refLoStr)
		if err != nil {
			t.Fatal(err)
		}
		refHi, err := ParseDec(refHiStr)
		if err != nil {
			t.Fatal(err)
		}
		// True value lies in (refLo, refHi); certified interval MUST contain at least one point of [refLo, refHi],
		// and since width(iv) >> width([refLo, refHi]), iv must strictly enclose [refLo, refHi].
		if !iv.ContainsRat(refLo) || !iv.ContainsRat(refHi) {
			t.Fatalf("%s = [%s, %s] does not enclose [%s, %s]",
				name, iv.Lo.Text('g', 42), iv.Hi.Text('g', 42), refLoStr, refHiStr)
		}
		if iv.Width() > 1e-30 {
			t.Fatalf("%s too wide at prec=%d: %g", name, iv.Prec, iv.Width())
		}
	}

	pi := IVConstPi(128)
	e := IVConstE(128)
	ln2 := IVLn2(128)

	checkEnclosed("pi", pi,
		"3.141592653589793238462643383279502884197169399",
		"3.141592653589793238462643383279502884197169400")
	checkEnclosed("e", e,
		"2.718281828459045235360287471352662497757247093",
		"2.718281828459045235360287471352662497757247094")
	checkEnclosed("ln2", ln2,
		"0.693147180559945309417232121458176568075500134",
		"0.693147180559945309417232121458176568075500135")

	// exp(1) encloses e; exp(-1) encloses 1/e.
	exp1, err := IVExp(NewIntervalFromInt(NewInt(1), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("exp(1)", exp1,
		"2.718281828459045235360287471352662497757247093",
		"2.718281828459045235360287471352662497757247094")

	expM1, err := IVExp(NewIntervalFromInt(NewInt(-1), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("exp(-1)", expM1,
		"0.367879441171442321595523770161460867445811131",
		"0.367879441171442321595523770161460867445811132")

	// exp(10) (magnitude ~2.2e4, so 128 bits gives ~34 digits -> check 40 digits overlap)
	exp10, err := IVExp(NewIntervalFromInt(NewInt(10), 128))
	if err != nil {
		t.Fatal(err)
	}
	exp10RefLo, _ := ParseDec("22026.465794806716516957900645284244366353512")
	exp10RefHi, _ := ParseDec("22026.465794806716516957900645284244366353513")
	if !exp10.ContainsRat(exp10RefLo) || !exp10.ContainsRat(exp10RefHi) {
		t.Fatalf("exp(10) = [%s, %s] does not enclose reference",
			exp10.Lo.Text('g', 42), exp10.Hi.Text('g', 42))
	}

	// ln(e) encloses 1; ln(10)
	lnE, err := IVLn(e)
	if err != nil {
		t.Fatal(err)
	}
	if !lnE.ContainsBigRat(big.NewRat(1, 1)) {
		t.Fatalf("ln(e) = %s does not contain 1", lnE)
	}
	ln10, err := IVLn(NewIntervalFromInt(NewInt(10), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("ln(10)", ln10,
		"2.302585092994045684017991454684364207601101488",
		"2.302585092994045684017991454684364207601101489")

	if _, err := IVLn(NewIntervalFromInt(NewInt(0), 128)); err == nil {
		t.Fatal("expected domain error for ln(0)")
	}

	// sin(1), cos(1), sin(pi/6) = 1/2, sin(1000)
	sin1, err := IVSin(NewIntervalFromInt(NewInt(1), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("sin(1)", sin1,
		"0.841470984807896506652502321630298999622563060",
		"0.841470984807896506652502321630298999622563061")

	cos1, err := IVCos(NewIntervalFromInt(NewInt(1), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("cos(1)", cos1,
		"0.540302305868139717400936607442976603732310420",
		"0.540302305868139717400936607442976603732310421")

	piOver6, err := pi.Div(NewIntervalFromInt(NewInt(6), 128))
	if err != nil {
		t.Fatal(err)
	}
	sin30, err := IVSin(piOver6)
	if err != nil {
		t.Fatal(err)
	}
	if !sin30.ContainsBigRat(big.NewRat(1, 2)) {
		t.Fatalf("sin(pi/6) = %s does not contain 1/2", sin30)
	}

	sin1000, err := IVSin(NewIntervalFromInt(NewInt(1000), 128))
	if err != nil {
		t.Fatal(err)
	}
	checkEnclosed("sin(1000)", sin1000,
		"0.826879540532002560255887429109218141212724967",
		"0.826879540532002560255887429109218141212724968")

	// Wide interval & critical-point clamping
	wide, _ := NewIntervalFromEndpoints(big.NewRat(0, 1), big.NewRat(7, 1), 128)
	sinWide, err := IVSin(wide)
	if err != nil || sinWide.LoFloat() != -1 || sinWide.HiFloat() != 1 {
		t.Fatalf("sin([0,7]) expected [-1,1], got %s (%v)", sinWide, err)
	}
	peakWin, _ := NewIntervalFromEndpoints(big.NewRat(0, 1), big.NewRat(2, 1), 128)
	sinPeak, err := IVSin(peakWin)
	if err != nil || sinPeak.HiFloat() != 1 || sinPeak.LoFloat() < 0 {
		t.Fatalf("sin([0,2]) expected [0,1], got %s (%v)", sinPeak, err)
	}
	troughWin, _ := NewIntervalFromEndpoints(big.NewRat(2, 1), big.NewRat(4, 1), 128)
	cosTrough, err := IVCos(troughWin)
	if err != nil || cosTrough.LoFloat() != -1 {
		t.Fatalf("cos([2,4]) expected lo=-1, got %s (%v)", cosTrough, err)
	}

	// tan(pi/4) encloses 1; tan([1, 2]) errors (pole at pi/2).
	piOver4, _ := pi.Div(NewIntervalFromInt(NewInt(4), 128))
	tan45, err := IVTan(piOver4)
	if err != nil || !tan45.ContainsBigRat(big.NewRat(1, 1)) {
		t.Fatalf("tan(pi/4) = %s does not contain 1 (%v)", tan45, err)
	}
	if _, err := IVTan(NewIntervalFromInt(NewInt(1), 128).Hull(NewIntervalFromInt(NewInt(2), 128))); err == nil {
		t.Fatal("expected tan pole error on [1, 2]")
	}
}

func TestQuinticRootAndBisect(t *testing.T) {
	// Plastic constant: x^5 - x - 1 = 0 on [1, 2].
	f := func(x *Interval) (*Interval, error) {
		x5, err := x.PowInt(5)
		if err != nil {
			return nil, err
		}
		return x5.Sub(x).Sub(NewIntervalFromInt(NewInt(1), x.Prec)), nil
	}
	df := func(x *Interval) (*Interval, error) {
		x4, err := x.PowInt(4)
		if err != nil {
			return nil, err
		}
		return x4.Mul(NewIntervalFromInt(NewInt(5), x.Prec)).Sub(NewIntervalFromInt(NewInt(1), x.Prec)), nil
	}

	tol := big.NewRat(1, 1_000_000_000_000) // 1e-12
	res, err := BisectRoot(f, df, big.NewRat(1, 1), big.NewRat(2, 1), tol, 128, 100)
	if err != nil {
		t.Fatalf("BisectRoot quintic failed: %v", err)
	}
	if !res.Verified || !res.Unique {
		t.Fatalf("expected Verified=true, Unique=true; got %+v", res)
	}
	if res.Width >= 1e-12 {
		t.Fatalf("root width %g not < 1e-12", res.Width)
	}
	// Verify root encloses known value 1.16730397826141868425604589985484
	ref, _ := ParseDec("1.16730397826141868425604589985484")
	if !res.Root.ContainsRat(ref) {
		t.Fatalf("quintic root %s does not enclose reference %s", res.Root, ref)
	}
	// Verify sign change strictly at endpoints.
	fl, _ := f(makeInterval(res.Root.Lo, res.Root.Lo, res.Root.Prec))
	fh, _ := f(makeInterval(res.Root.Hi, res.Root.Hi, res.Root.Prec))
	if !(fl.Hi.Sign() < 0 && fh.Lo.Sign() > 0) {
		t.Fatalf("endpoint sign change failed: f(lo)=%s, f(hi)=%s", fl, fh)
	}

	// Pure bisection (df == nil).
	resBis, err := BisectRoot(f, nil, big.NewRat(1, 1), big.NewRat(2, 1), tol, 128, 200)
	if err != nil || !resBis.Verified || resBis.Width >= 1e-12 || !resBis.Root.ContainsRat(ref) {
		t.Fatalf("pure bisection quintic failed: %+v (%v)", resBis, err)
	}

	// No root interval must error.
	if _, err := BisectRoot(f, df, big.NewRat(2, 1), big.NewRat(3, 1), tol, 128, 50); err == nil {
		t.Fatal("expected error for root-free interval [2, 3]")
	}
}

func TestCollatzExactAndSieve(t *testing.T) {
	// Classic known values.
	s27, p27, err := CollatzSteps(NewInt(27))
	if err != nil || s27 != 111 || !p27.Equal(NewInt(9232)) {
		t.Fatalf("Collatz(27) expected (111, 9232), got (%d, %s), err=%v", s27, p27, err)
	}
	s1, p1, err := CollatzSteps(NewInt(1))
	if err != nil || s1 != 0 || !p1.Equal(NewInt(1)) {
		t.Fatalf("Collatz(1) expected (0, 1), got (%d, %s), err=%v", s1, p1, err)
	}
	if _, _, err := CollatzSteps(NewInt(0)); err == nil {
		t.Fatal("expected error for Collatz(0)")
	}

	// Overflow-free big-int promotion test: n = maxCollatzU64 + 2 (odd, guaranteed immediate overflow in 3n+1!).
	huge := NewIntFromUint64(maxCollatzU64 + 2)
	if !huge.V.IsUint64() {
		t.Fatal("test setup expected huge to fit in uint64")
	}
	// If it's even, bump by 1 so first step triggers 3*x+1 > MaxUint64.
	if huge.V.Bit(0) == 0 {
		huge = huge.Add(NewInt(1))
	}
	sHuge, pHuge, err := CollatzSteps(huge)
	if err != nil || sHuge <= 0 || pHuge.Cmp(NewIntFromUint64(math.MaxUint64)) <= 0 {
		t.Fatalf("expected overflow-safe peak > MaxUint64, got steps=%d, peak=%s, err=%v", sHuge, pHuge, err)
	}

	// Exhaustive [1, 100000] check.
	cr, err := CollatzRange(NewInt(1), NewInt(100_000))
	if err != nil {
		t.Fatal(err)
	}
	// Known exact values for [1, 100000]: max steps 350 at 77031; max peak 1570824736 at 77671.
	if cr.MaxSteps != 350 || !cr.MaxStepN.Equal(NewInt(77031)) {
		t.Fatalf("CollatzRange(1,100000) max steps expected 350 at 77031, got %d at %s", cr.MaxSteps, cr.MaxStepN)
	}
	if !cr.MaxPeak.Equal(NewInt(1570824736)) || !cr.MaxPeakN.Equal(NewInt(77671)) {
		t.Fatalf("CollatzRange(1,100000) max peak expected 1570824736 at 77671, got %s at %s", cr.MaxPeak, cr.MaxPeakN)
	}

	// Sieve rule soundness for k = 1..8.
	for k := 1; k <= 8; k++ {
		rules, err := CollatzSieve(k)
		if err != nil {
			t.Fatalf("CollatzSieve(%d) failed: %v", k, err)
		}
		if len(rules) == 0 {
			t.Fatalf("CollatzSieve(%d) returned 0 rules", k)
		}
		mod := int64(1) << uint(k)
		for _, r := range rules {
			if err := VerifyCollatzRule(r); err != nil {
				t.Fatalf("VerifyCollatzRule failed for k=%d, r=%+v: %v", k, r, err)
			}
			// Empirically confirm exact affine output & strict contraction for t = 0..20.
			rv, _ := r.Residue.ToInt64()
			av, _ := r.A.ToInt64()
			bv, _ := r.B.ToInt64()
			for tVal := int64(0); tVal <= 20; tVal++ {
				n := mod*tVal + rv
				if n < 2 {
					continue
				}
				cur := n
				for step := 0; step < r.Steps; step++ {
					if cur%2 == 0 {
						cur /= 2
					} else {
						cur = 3*cur + 1
					}
				}
				want := av*tVal + bv
				if cur != want {
					t.Fatalf("rule mismatch k=%d r=%d t=%d: got %d, want %d", k, rv, tVal, cur, want)
				}
				if cur >= n {
					t.Fatalf("rule did NOT contract: k=%d r=%d n=%d -> %d", k, rv, n, cur)
				}
			}
		}
	}

	// Tampered rule must fail VerifyCollatzRule.
	badRule := CollatzRule{K: 2, Residue: NewInt(3), Steps: 1, A: NewInt(3), B: NewInt(1)}
	if err := VerifyCollatzRule(badRule); err == nil {
		t.Fatal("expected tampered Collatz rule to fail verification")
	}
}

func TestExponentBoundsAndMinInt64(t *testing.T) {
	// Int.Pow bounds & bit-growth.
	if _, err := NewInt(2).Pow(NewInt(999_999_999)); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 2^999999999, got %v", err)
	}
	hugeBase, err := NewInt(10).Pow(NewInt(2000))
	if err != nil {
		t.Fatalf("10^2000 should succeed: %v", err)
	}
	if _, err := hugeBase.Pow(NewInt(10_000)); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for (10^2000)^10000 bit growth, got %v", err)
	}
	// Unit bases stay O(1) even for huge exponents.
	if v, err := NewInt(1).Pow(NewInt(999_999_999)); err != nil || !v.Equal(NewInt(1)) {
		t.Fatalf("1^999999999 failed: %v, %v", v, err)
	}
	if v, err := NewInt(-1).Pow(NewInt(999_999_999)); err != nil || !v.Equal(NewInt(-1)) {
		t.Fatalf("(-1)^999999999 failed: %v, %v", v, err)
	}
	if v, err := NewInt(0).Pow(NewInt(999_999_999)); err != nil || !v.Equal(NewInt(0)) {
		t.Fatalf("0^999999999 failed: %v, %v", v, err)
	}

	// Rat.PowInt bounds & MinInt64 safety.
	if _, err := NewRat(3, 2).PowInt(999_999_999); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for (3/2)^999999999, got %v", err)
	}
	if _, err := NewRat(2, 1).PowInt(-999_999_999); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 2^-999999999, got %v", err)
	}
	if _, err := NewRat(2, 1).PowInt(math.MinInt64); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 2^MinInt64, got %v", err)
	}
	if _, err := NewRat(0, 1).PowInt(math.MinInt64); !errors.Is(err, errDivByZero) {
		t.Fatalf("expected errDivByZero for 0^MinInt64, got %v", err)
	}
	if v, err := NewRat(1, 1).PowInt(math.MinInt64); err != nil || !v.Equal(NewRat(1, 1)) {
		t.Fatalf("1^MinInt64 failed: %v, %v", v, err)
	}
	if v, err := NewRat(-1, 1).PowInt(math.MinInt64); err != nil || !v.Equal(NewRat(1, 1)) {
		t.Fatalf("(-1)^MinInt64 failed: %v, %v", v, err)
	}
	if _, err := (&Rat{V: new(big.Rat).SetInt(hugeBase.V)}).PowInt(10_000); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for huge Rat numerator bit growth, got %v", err)
	}

	// ParseDec bounds & int64 underflow guard.
	if _, err := ParseDec("1e-99999999"); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 1e-99999999, got %v", err)
	}
	if _, err := ParseDec("1e99999999"); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 1e99999999, got %v", err)
	}
	if _, err := ParseDec("0.1e-9223372036854775808"); !errors.Is(err, errExpLimit) {
		t.Fatalf("expected errExpLimit for 0.1e-MinInt64 underflow, got %v", err)
	}
	if v, err := ParseDec("0e-99999999"); err != nil || !v.IsZero() {
		t.Fatalf("0e-99999999 should return 0, got %v, %v", v, err)
	}
	if v, err := ParseDec("1e-100"); err != nil || v.Sign() <= 0 {
		t.Fatalf("1e-100 should succeed, got %v, %v", v, err)
	}
}

func TestSelfridgeLimitCheck(t *testing.T) {
	// For n = 1000000000039, D = 5 gives Jacobi(5, n) == 1 so maxSteps = 1 must return errSelfridgeLimit.
	n, ok := new(big.Int).SetString("1000000000039", 10)
	if !ok {
		t.Fatal("failed to parse test prime")
	}
	D, foundFactor, err := selfridgeD(n, 0)
	if !errors.Is(err, errSelfridgeLimit) || foundFactor || D != 0 {
		t.Fatalf("expected errSelfridgeLimit for maxSteps=0, got D=%d factor=%v err=%v", D, foundFactor, err)
	}
	// Normal limit finds a valid D with Jacobi(D, n) == -1.
	D, foundFactor, err = selfridgeD(n, 10000)
	if err != nil || foundFactor || big.Jacobi(big.NewInt(D), n) != -1 {
		t.Fatalf("expected valid Selfridge D, got D=%d factor=%v err=%v", D, foundFactor, err)
	}
}

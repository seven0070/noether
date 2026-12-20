package num

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
)

// detMRBases are the first 12 primes; deterministic for all n < 3.317e24 (including all n < 2^64).
var detMRBases = []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

var smallPrimes = []uint64{
	2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
	73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
	179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
	283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
	419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
	547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
	661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
	811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
	947, 953, 967, 971, 977, 983, 991, 997,
}

var (
	twoTo64        = new(big.Int).Lsh(bigOne, 64)
	errPrimeCert   = errors.New("num: invalid prime certificate")
	errNotPrime    = errors.New("num: number is not prime")
	errFactorLimit = errors.New("num: factoring n-1 exceeded budget")
	errMaxCertDep  = errors.New("num: prime certificate nesting too deep")
)

const maxPrimeCertDepth = 256

// IsPrime tests primality honestly:
//   - n < 2^64: deterministic Miller-Rabin with 12 bases -> ProvedPrime or Composite
//   - n >= 2^64: BPSW (base-2 strong PRP + square check + Selfridge strong Lucas PRP)
//     -> ProbabilisticPrime (never ProvedPrime!) or Composite.
func IsPrime(n *Int) (PrimeStatus, PrimeCert) {
	nv := n.bigVal()
	nStr := nv.String()
	if nv.Cmp(bigTwo) < 0 {
		return Composite, PrimeCert{N: nStr, Kind: "small", Status: Composite}
	}
	if nv.Cmp(twoTo64) < 0 {
		if detMillerRabin(nv) {
			bases := make([]uint64, len(detMRBases))
			copy(bases, detMRBases)
			return ProvedPrime, PrimeCert{
				N:      nStr,
				Kind:   "det_mr",
				Status: ProvedPrime,
				Bases:  bases,
			}
		}
		return Composite, PrimeCert{
			N:      nStr,
			Kind:   "det_mr",
			Status: Composite,
		}
	}
	ok, err := isBPSW(nv)
	if err != nil {
		// Selfridge parameter search exhausted (theoretical only): base-2 SPRP already passed
		// and n is not a perfect square, so never claim Composite or ProvedPrime.
		return ProbabilisticPrime, PrimeCert{
			N:      nStr,
			Kind:   "sprp2",
			Status: ProbabilisticPrime,
		}
	}
	if ok {
		return ProbabilisticPrime, PrimeCert{
			N:      nStr,
			Kind:   "bpsw",
			Status: ProbabilisticPrime,
		}
	}
	return Composite, PrimeCert{
		N:      nStr,
		Kind:   "bpsw",
		Status: Composite,
	}
}

func detMillerRabin(n *big.Int) bool {
	if n.Cmp(bigTwo) < 0 {
		return false
	}
	for _, p := range detMRBases {
		bp := new(big.Int).SetUint64(p)
		c := n.Cmp(bp)
		if c == 0 {
			return true
		}
		if new(big.Int).Rem(n, bp).Sign() == 0 {
			return false
		}
	}
	nMinus1 := new(big.Int).Sub(n, bigOne)
	d := new(big.Int).Set(nMinus1)
	s := d.TrailingZeroBits()
	d.Rsh(d, s)
	for _, base := range detMRBases {
		b := new(big.Int).SetUint64(base)
		if b.Cmp(n) >= 0 {
			continue
		}
		if !millerRabinBasePrepared(n, nMinus1, d, s, b) {
			return false
		}
	}
	return true
}

func millerRabinBasePrepared(n, nMinus1, d *big.Int, s uint, a *big.Int) bool {
	x := new(big.Int).Exp(a, d, n)
	if x.Cmp(bigOne) == 0 || x.Cmp(nMinus1) == 0 {
		return true
	}
	for i := uint(1); i < s; i++ {
		x.Mul(x, x)
		x.Mod(x, n)
		if x.Cmp(nMinus1) == 0 {
			return true
		}
		if x.Cmp(bigOne) == 0 {
			return false
		}
	}
	return false
}

// isBPSW executes the Baillie-PSW test: small-prime trial division, base-2 strong PRP,
// perfect-square rejection, and strong Lucas probable prime test with Selfridge parameters.
func isBPSW(n *big.Int) (bool, error) {
	if n.Cmp(bigTwo) < 0 {
		return false, nil
	}
	for _, p := range smallPrimes {
		bp := new(big.Int).SetUint64(p)
		if n.Cmp(bp) == 0 {
			return true, nil
		}
		if new(big.Int).Rem(n, bp).Sign() == 0 {
			return false, nil
		}
	}
	if n.Bit(0) == 0 {
		return false, nil
	}
	// Base-2 strong probable prime check.
	nMinus1 := new(big.Int).Sub(n, bigOne)
	d := new(big.Int).Set(nMinus1)
	s := d.TrailingZeroBits()
	d.Rsh(d, s)
	if !millerRabinBasePrepared(n, nMinus1, d, s, bigTwo) {
		return false, nil
	}
	// Perfect square check (guarantees Selfridge loop terminates).
	sq := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(sq, sq).Cmp(n) == 0 {
		return false, nil
	}
	// Selfridge parameters: D = 5, -7, 9, -11, ... first D with Jacobi(D, n) == -1.
	D, foundFactor, err := selfridgeD(n, 10000)
	if err != nil {
		return false, err
	}
	if foundFactor {
		return false, nil
	}
	return isStrongLucasPRP(n, D), nil
}

var errSelfridgeLimit = errors.New("num: Selfridge parameter search exceeded iteration limit")

// selfridgeD searches D = 5, -7, 9, -11, ... for the first D with Jacobi(D, n) == -1.
// Returns foundFactor=true if Jacobi(D, n) == 0 (witnessing n is composite), or
// errSelfridgeLimit if maxSteps is exhausted without finding Jacobi(D, n) == -1.
func selfridgeD(n *big.Int, maxSteps int) (D int64, foundFactor bool, err error) {
	D = 5
	for i := 0; i < maxSteps; i++ {
		j := big.Jacobi(big.NewInt(D), n)
		if j == 0 {
			return 0, true, nil
		}
		if j == -1 {
			return D, false, nil
		}
		if D > 0 {
			D = -(D + 2)
		} else {
			D = -D + 2
		}
	}
	return 0, false, fmt.Errorf("%w after %d iterations", errSelfridgeLimit, maxSteps)
}

// isStrongLucasPRP tests whether odd composite-free n satisfies the strong Lucas PRP test
// with P=1, Q=(1-D)/4.
func isStrongLucasPRP(n *big.Int, D int64) bool {
	bigD := big.NewInt(D)
	bigP := bigOne
	bigQ := big.NewInt((1 - D) / 4)
	inv2 := new(big.Int).ModInverse(bigTwo, n)
	if inv2 == nil {
		return false
	}
	// Factor n + 1 = d * 2^s.
	nPlus1 := new(big.Int).Add(n, bigOne)
	d := new(big.Int).Set(nPlus1)
	s := d.TrailingZeroBits()
	d.Rsh(d, s)

	// Lucas chain state (U_k, V_k, Q^k) mod n.
	u := big.NewInt(1)
	v := big.NewInt(1) // P = 1
	qk := new(big.Int).Mod(bigQ, n)

	// Helper: double step (U_2m, V_2m, Q^2m)
	tmp1 := new(big.Int)
	tmp2 := new(big.Int)
	double := func() {
		u.Mul(u, v)
		u.Mod(u, n)
		v.Mul(v, v)
		tmp1.Lsh(qk, 1)
		v.Sub(v, tmp1)
		v.Mod(v, n)
		qk.Mul(qk, qk)
		qk.Mod(qk, n)
	}
	// Helper: increment step (U_{m+1}, V_{m+1}, Q^{m+1}) for P = 1
	stepOne := func() {
		// U_{m+1} = (P*U_m + V_m)/2
		tmp1.Add(u, v)
		tmp1.Mul(tmp1, inv2)
		tmp1.Mod(tmp1, n)
		// V_{m+1} = (D*U_m + P*V_m)/2
		tmp2.Mul(bigD, u)
		tmp2.Add(tmp2, v)
		tmp2.Mul(tmp2, inv2)
		tmp2.Mod(tmp2, n)
		u.Set(tmp1)
		v.Set(tmp2)
		qk.Mul(qk, bigQ)
		qk.Mod(qk, n)
	}

	for i := d.BitLen() - 2; i >= 0; i-- {
		double()
		if d.Bit(i) == 1 {
			stepOne()
		}
	}
	// Check U_d == 0 (mod n) or V_d == 0 (mod n).
	if u.Sign() == 0 || v.Sign() == 0 {
		return true
	}
	// Check V_{d * 2^r} == 0 (mod n) for r = 1 .. s-1.
	for r := uint(1); r < s; r++ {
		v.Mul(v, v)
		tmp1.Lsh(qk, 1)
		v.Sub(v, tmp1)
		v.Mod(v, n)
		if v.Sign() == 0 {
			return true
		}
		qk.Mul(qk, qk)
		qk.Mod(qk, n)
	}
	_ = bigP
	return false
}

// VerifyPrimeCert independently verifies a PrimeCert ("det_mr", "pratt", or "pocklington").
// BPSW / ProbabilisticPrime / Composite certificates are strictly rejected.
func VerifyPrimeCert(c PrimeCert) error {
	return verifyPrimeCertDepth(c, 0)
}

func verifyPrimeCertDepth(c PrimeCert, depth int) error {
	if depth > maxPrimeCertDepth {
		return errMaxCertDep
	}
	if c.Status != ProvedPrime {
		return fmt.Errorf("%w: status %q is not %q", errPrimeCert, c.Status, ProvedPrime)
	}
	n, err := parseStrictPosDec(c.N)
	if err != nil {
		return fmt.Errorf("%w: invalid n %q: %v", errPrimeCert, c.N, err)
	}
	if n.Cmp(bigTwo) < 0 {
		return fmt.Errorf("%w: n=%s must be >= 2", errPrimeCert, n.String())
	}
	switch c.Kind {
	case "det_mr":
		if n.Cmp(twoTo64) >= 0 {
			return fmt.Errorf("%w: det_mr only valid for n < 2^64, got %s", errPrimeCert, n.String())
		}
		if !detMillerRabin(n) {
			return fmt.Errorf("%w: det_mr failed for %s", errPrimeCert, n.String())
		}
		return nil
	case "pratt":
		return verifyPrattCert(n, c, depth)
	case "pocklington":
		return verifyPocklingtonCert(n, c, depth)
	default:
		return fmt.Errorf("%w: unsupported certificate kind %q", errPrimeCert, c.Kind)
	}
}

func parseStrictPosDec(s string) (*big.Int, error) {
	if s == "" {
		return nil, errors.New("empty string")
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return nil, fmt.Errorf("non-decimal character %q", s[i])
		}
	}
	n, ok := new(big.Int).SetString(s, 10)
	if !ok || n.Sign() <= 0 {
		return nil, errors.New("not a positive integer")
	}
	// Reject non-canonical leading zeros like "07".
	if n.String() != s {
		return nil, errors.New("non-canonical decimal encoding")
	}
	return n, nil
}

func verifyPrattCert(n *big.Int, c PrimeCert, depth int) error {
	if n.Cmp(bigTwo) == 0 || n.Cmp(bigThree) == 0 {
		return nil
	}
	if n.Bit(0) == 0 {
		return fmt.Errorf("%w: pratt n=%s is even", errPrimeCert, n.String())
	}
	a, err := parseStrictPosDec(c.Base)
	if err != nil {
		return fmt.Errorf("%w: pratt invalid base %q: %v", errPrimeCert, c.Base, err)
	}
	if a.Cmp(bigOne) <= 0 || a.Cmp(n) >= 0 {
		return fmt.Errorf("%w: pratt base %s out of range (1, %s)", errPrimeCert, a.String(), n.String())
	}
	nMinus1 := new(big.Int).Sub(n, bigOne)
	if new(big.Int).Exp(a, nMinus1, n).Cmp(bigOne) != 0 {
		return fmt.Errorf("%w: pratt Fermat check failed: %s^(%s-1) != 1 (mod %s)", errPrimeCert, a.String(), n.String(), n.String())
	}
	if len(c.Factors) == 0 {
		return fmt.Errorf("%w: pratt certificate for %s missing factors of n-1", errPrimeCert, n.String())
	}
	prod := big.NewInt(1)
	seen := make(map[string]bool, len(c.Factors))
	for _, f := range c.Factors {
		q, err := parseStrictPosDec(f.Prime)
		if err != nil {
			return fmt.Errorf("%w: pratt invalid factor %q: %v", errPrimeCert, f.Prime, err)
		}
		if q.Cmp(bigTwo) < 0 || f.Exp < 1 {
			return fmt.Errorf("%w: pratt factor %s^%d invalid", errPrimeCert, q.String(), f.Exp)
		}
		if seen[f.Prime] {
			return fmt.Errorf("%w: pratt duplicate factor %s", errPrimeCert, f.Prime)
		}
		seen[f.Prime] = true
		if err := verifyFactorPrimality(q, f.Cert, depth+1); err != nil {
			return err
		}
		// Check a^((n-1)/q) != 1 (mod n).
		expQ := new(big.Int).Quo(nMinus1, q)
		remCheck := new(big.Int).Rem(nMinus1, q)
		if remCheck.Sign() != 0 {
			return fmt.Errorf("%w: pratt factor %s does not divide n-1=%s", errPrimeCert, q.String(), nMinus1.String())
		}
		if new(big.Int).Exp(a, expQ, n).Cmp(bigOne) == 0 {
			return fmt.Errorf("%w: pratt order check failed: %s^((n-1)/%s) == 1 (mod %s)", errPrimeCert, a.String(), q.String(), n.String())
		}
		pe := new(big.Int).Exp(q, big.NewInt(int64(f.Exp)), nil)
		prod.Mul(prod, pe)
	}
	if prod.Cmp(nMinus1) != 0 {
		return fmt.Errorf("%w: pratt factor product %s != n-1 (%s)", errPrimeCert, prod.String(), nMinus1.String())
	}
	return nil
}

func verifyPocklingtonCert(n *big.Int, c PrimeCert, depth int) error {
	if n.Cmp(bigTwo) == 0 || n.Cmp(bigThree) == 0 {
		return nil
	}
	if n.Bit(0) == 0 {
		return fmt.Errorf("%w: pocklington n=%s is even", errPrimeCert, n.String())
	}
	a, err := parseStrictPosDec(c.Base)
	if err != nil {
		return fmt.Errorf("%w: pocklington invalid base %q: %v", errPrimeCert, c.Base, err)
	}
	if a.Cmp(bigOne) <= 0 || a.Cmp(n) >= 0 {
		return fmt.Errorf("%w: pocklington base %s out of range (1, %s)", errPrimeCert, a.String(), n.String())
	}
	nMinus1 := new(big.Int).Sub(n, bigOne)
	if new(big.Int).Exp(a, nMinus1, n).Cmp(bigOne) != 0 {
		return fmt.Errorf("%w: pocklington Fermat check failed for %s", errPrimeCert, n.String())
	}
	if len(c.Factors) == 0 {
		return fmt.Errorf("%w: pocklington certificate for %s missing factors of F", errPrimeCert, n.String())
	}
	F := big.NewInt(1)
	seen := make(map[string]bool, len(c.Factors))
	for _, f := range c.Factors {
		q, err := parseStrictPosDec(f.Prime)
		if err != nil {
			return fmt.Errorf("%w: pocklington invalid factor %q: %v", errPrimeCert, f.Prime, err)
		}
		if q.Cmp(bigTwo) < 0 || f.Exp < 1 {
			return fmt.Errorf("%w: pocklington factor %s^%d invalid", errPrimeCert, q.String(), f.Exp)
		}
		if seen[f.Prime] {
			return fmt.Errorf("%w: pocklington duplicate factor %s", errPrimeCert, f.Prime)
		}
		seen[f.Prime] = true
		if err := verifyFactorPrimality(q, f.Cert, depth+1); err != nil {
			return err
		}
		expQ, rem := new(big.Int).QuoRem(nMinus1, q, new(big.Int))
		if rem.Sign() != 0 {
			return fmt.Errorf("%w: pocklington factor %s does not divide n-1", errPrimeCert, q.String())
		}
		val := new(big.Int).Exp(a, expQ, n)
		val.Sub(val, bigOne)
		g := new(big.Int).GCD(nil, nil, val, n)
		if g.Cmp(bigOne) != 0 {
			return fmt.Errorf("%w: pocklington gcd check failed for q=%s (gcd=%s)", errPrimeCert, q.String(), g.String())
		}
		pe := new(big.Int).Exp(q, big.NewInt(int64(f.Exp)), nil)
		F.Mul(F, pe)
	}
	if new(big.Int).Rem(nMinus1, F).Sign() != 0 {
		return fmt.Errorf("%w: pocklington F=%s does not divide n-1=%s", errPrimeCert, F.String(), nMinus1.String())
	}
	if new(big.Int).Mul(F, F).Cmp(n) <= 0 {
		return fmt.Errorf("%w: pocklington requires F^2 > n (F=%s, n=%s)", errPrimeCert, F.String(), n.String())
	}
	return nil
}

func verifyFactorPrimality(q *big.Int, cert *PrimeCert, depth int) error {
	if cert != nil {
		if cert.N != q.String() {
			return fmt.Errorf("%w: nested cert n=%q does not match factor %s", errPrimeCert, cert.N, q.String())
		}
		return verifyPrimeCertDepth(*cert, depth)
	}
	// Only 2 and 3 are accepted without a nested certificate.
	if q.Cmp(bigTwo) == 0 || q.Cmp(bigThree) == 0 {
		return nil
	}
	return fmt.Errorf("%w: missing nested certificate for factor %s", errPrimeCert, q.String())
}

// GeneratePrattCert builds a kernel-verifiable recursive Pratt certificate for prime n.
// Returns an error if n is composite or if factoring n-1 exceeds the built-in budget.
func GeneratePrattCert(n *Int) (PrimeCert, error) {
	return genPrattDepth(n.bigVal(), 0)
}

func genPrattDepth(n *big.Int, depth int) (PrimeCert, error) {
	if depth > maxPrimeCertDepth {
		return PrimeCert{}, errMaxCertDep
	}
	if n.Cmp(bigTwo) < 0 {
		return PrimeCert{}, fmt.Errorf("%w: %s", errNotPrime, n.String())
	}
	if n.Cmp(bigTwo) == 0 || n.Cmp(bigThree) == 0 {
		return PrimeCert{N: n.String(), Kind: "pratt", Status: ProvedPrime}, nil
	}
	if n.Bit(0) == 0 {
		return PrimeCert{}, fmt.Errorf("%w: %s is even", errNotPrime, n.String())
	}
	status, _ := IsPrime(&Int{V: n})
	if status == Composite {
		return PrimeCert{}, fmt.Errorf("%w: %s is composite", errNotPrime, n.String())
	}

	nMinus1 := new(big.Int).Sub(n, bigOne)
	facMap, err := factorComplete(nMinus1)
	if err != nil {
		return PrimeCert{}, err
	}
	keys := make([]*big.Int, 0, len(facMap))
	for _, entry := range facMap {
		keys = append(keys, entry.p)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i].Cmp(keys[j]) < 0 })

	factors := make([]PrimeFactorCert, 0, len(keys))
	for _, q := range keys {
		entry := facMap[q.String()]
		var sub *PrimeCert
		if q.Cmp(bigThree) > 0 {
			sc, err := genPrattDepth(q, depth+1)
			if err != nil {
				return PrimeCert{}, err
			}
			sub = &sc
		}
		factors = append(factors, PrimeFactorCert{
			Prime: q.String(),
			Exp:   entry.exp,
			Cert:  sub,
		})
	}

	// Find a primitive root a mod n.
	for aInt := int64(2); aInt < 10000; aInt++ {
		a := big.NewInt(aInt)
		if a.Cmp(n) >= 0 {
			break
		}
		if new(big.Int).Exp(a, nMinus1, n).Cmp(bigOne) != 0 {
			return PrimeCert{}, fmt.Errorf("%w: Fermat test failed for %s", errNotPrime, n.String())
		}
		ok := true
		for _, q := range keys {
			expQ := new(big.Int).Quo(nMinus1, q)
			if new(big.Int).Exp(a, expQ, n).Cmp(bigOne) == 0 {
				ok = false
				break
			}
		}
		if ok {
			return PrimeCert{
				N:       n.String(),
				Kind:    "pratt",
				Status:  ProvedPrime,
				Base:    a.String(),
				Factors: factors,
			}, nil
		}
	}
	return PrimeCert{}, fmt.Errorf("num: no primitive root found < 10000 for %s", n.String())
}

type factorEntry struct {
	p   *big.Int
	exp int
}

func factorComplete(n *big.Int) (map[string]*factorEntry, error) {
	rem := new(big.Int).Set(n)
	res := make(map[string]*factorEntry)
	addFac := func(p *big.Int) {
		k := p.String()
		if e, ok := res[k]; ok {
			e.exp++
		} else {
			res[k] = &factorEntry{p: new(big.Int).Set(p), exp: 1}
		}
	}

	// Trial division up to 10000.
	if rem.Bit(0) == 0 {
		for rem.Bit(0) == 0 {
			addFac(bigTwo)
			rem.Rsh(rem, 1)
		}
	}
	d := big.NewInt(3)
	tmp := new(big.Int)
	limit := big.NewInt(10000)
	for rem.Cmp(bigOne) > 0 && d.Cmp(limit) <= 0 {
		if new(big.Int).Mul(d, d).Cmp(rem) > 0 {
			break
		}
		for {
			q, r := new(big.Int).QuoRem(rem, d, tmp)
			if r.Sign() != 0 {
				break
			}
			addFac(d)
			rem.Set(q)
		}
		d.Add(d, bigTwo)
	}
	if rem.Cmp(bigOne) == 0 {
		return res, nil
	}
	// Recursively split remaining factor with Pollard's Rho (Brent variant).
	stack := []*big.Int{rem}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if cur.Cmp(bigOne) == 0 {
			continue
		}
		st, _ := IsPrime(&Int{V: cur})
		if st != Composite {
			addFac(cur)
			continue
		}
		f, err := pollardRhoBrent(cur)
		if err != nil {
			return nil, err
		}
		other := new(big.Int).Quo(cur, f)
		stack = append(stack, f, other)
	}
	return res, nil
}

func pollardRhoBrent(n *big.Int) (*big.Int, error) {
	if n.Bit(0) == 0 {
		return big.NewInt(2), nil
	}
	for cVal := int64(1); cVal < 32; cVal++ {
		c := big.NewInt(cVal)
		y := big.NewInt(2)
		r := int64(1)
		q := big.NewInt(1)
		g := big.NewInt(1)
		x := big.NewInt(0)
		ys := big.NewInt(0)
		diff := new(big.Int)
		fStep := func(v *big.Int) {
			v.Mul(v, v)
			v.Add(v, c)
			v.Mod(v, n)
		}
		const m = int64(128)
		iters := 0
		const maxIters = 200000
		for g.Cmp(bigOne) == 0 && iters < maxIters {
			x.Set(y)
			for i := int64(0); i < r; i++ {
				fStep(y)
			}
			k := int64(0)
			for k < r && g.Cmp(bigOne) == 0 && iters < maxIters {
				ys.Set(y)
				lim := m
				if r-k < lim {
					lim = r - k
				}
				for i := int64(0); i < lim; i++ {
					fStep(y)
					diff.Sub(x, y)
					diff.Abs(diff)
					q.Mul(q, diff)
					q.Mod(q, n)
					iters++
				}
				g.GCD(nil, nil, q, n)
				k += lim
			}
			r <<= 1
		}
		if g.Cmp(n) == 0 {
			g.Set(bigOne)
			for g.Cmp(bigOne) == 0 {
				fStep(ys)
				diff.Sub(x, ys)
				diff.Abs(diff)
				g.GCD(nil, nil, diff, n)
			}
		}
		if g.Cmp(bigOne) > 0 && g.Cmp(n) < 0 {
			return g, nil
		}
	}
	return nil, fmt.Errorf("%w: could not split %s", errFactorLimit, n.String())
}

// PrimeSieve returns all primes p with 2 <= p <= limit using the Sieve of Eratosthenes.
func PrimeSieve(limit int64) ([]int64, error) {
	if limit < 0 {
		return nil, errors.New("num: sieve limit must be non-negative")
	}
	if limit < 2 {
		return nil, nil
	}
	isComp := make([]bool, limit+1)
	isComp[0], isComp[1] = true, true
	sq := int64(math.Sqrt(float64(limit)))
	for i := int64(2); i <= sq; i++ {
		if !isComp[i] {
			for j := i * i; j <= limit; j += i {
				isComp[j] = true
			}
		}
	}
	primes := make([]int64, 0)
	for i := int64(2); i <= limit; i++ {
		if !isComp[i] {
			primes = append(primes, i)
		}
	}
	return primes, nil
}

// PrimeGaps scans [lo, hi] for all primes and reports count and the maximum consecutive gap.
func PrimeGaps(lo, hi *Int) (*PrimeGapResult, error) {
	lv, hv := lo.bigVal(), hi.bigVal()
	if lv.Cmp(hv) > 0 {
		return nil, fmt.Errorf("num: prime_gaps requires lo <= hi (got %s > %s)", lv.String(), hv.String())
	}
	if hv.Cmp(bigTwo) < 0 {
		return &PrimeGapResult{Count: 0, MaxGap: 0}, nil
	}
	start := new(big.Int).Set(lv)
	if start.Cmp(bigTwo) < 0 {
		start.Set(bigTwo)
	}

	// Fast sieve path for manageable ranges up to 10,000,000.
	if hv.IsInt64() && hv.Int64() <= 10_000_000 {
		hi64 := hv.Int64()
		lo64 := start.Int64()
		isComp := make([]bool, hi64+1)
		isComp[0], isComp[1] = true, true
		sq := int64(math.Sqrt(float64(hi64)))
		for i := int64(2); i <= sq; i++ {
			if !isComp[i] {
				for j := i * i; j <= hi64; j += i {
					isComp[j] = true
				}
			}
		}
		res := &PrimeGapResult{}
		prev := int64(-1)
		for i := lo64; i <= hi64; i++ {
			if isComp[i] {
				continue
			}
			res.Count++
			if prev != -1 {
				gap := i - prev
				if gap > res.MaxGap {
					res.MaxGap = gap
					res.GapStart = NewInt(prev)
					res.GapEnd = NewInt(i)
				}
			}
			prev = i
		}
		return res, nil
	}

	// Arbitrary-precision fallback using exact IsPrime.
	res := &PrimeGapResult{}
	var prev *big.Int
	cur := new(big.Int).Set(start)
	if cur.Cmp(bigTwo) == 0 {
		res.Count = 1
		prev = NewInt(2).V
		cur.SetInt64(3)
	} else if cur.Bit(0) == 0 {
		cur.Add(cur, bigOne)
	}
	gapBuf := new(big.Int)
	for cur.Cmp(hv) <= 0 {
		st, _ := IsPrime(&Int{V: cur})
		if st != Composite {
			res.Count++
			if prev != nil {
				gapBuf.Sub(cur, prev)
				if gapBuf.IsInt64() {
					g := gapBuf.Int64()
					if g > res.MaxGap {
						res.MaxGap = g
						res.GapStart = NewIntFromBig(prev)
						res.GapEnd = NewIntFromBig(cur)
					}
				}
			}
			prev = new(big.Int).Set(cur)
		}
		cur.Add(cur, bigTwo)
	}
	return res, nil
}

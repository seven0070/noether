package codegen

import "strings"

// emitDomainRuntime appends only the stdlib-only runtime sections actually referenced by body,
// keeping generated Go compact and keeping legacy programs byte-identical.
func emitDomainRuntime(body string) string {
	var b strings.Builder
	has := func(markers ...string) bool {
		for _, m := range markers {
			if strings.Contains(body, m) {
				return true
			}
		}
		return false
	}
	needCert := has("noeCert", "noeVerifyCert", "noeCollatzSieve", "noeCollatzRange", "noeIsPrimeBig", "noePrimeCertBig", "noeSolveCNF", "noePolyEq", "noeVerifySos", "noeBisectRoot", "noeBuckinghamPi", "noeSimulate", "noeGrobner", "noeIdealMem", "noeNullstellensatz", "noeMatDet", "noeMatInv", "noeMatCharpoly", "noeKrawczykSolve")
	needStatus := has("noeStatus", "noeCollatzSieve", "noeCollatzRange", "noePrimeCertBig", "noeSolveCNF", "noePolyEq", "noeVerifySos", "noeBisectRoot", "noeBuckinghamPi", "noeSimulate", "noeGrobner", "noeIdealMem", "noeNullstellensatz", "noeMatDet", "noeMatInv", "noeMatCharpoly", "noeKrawczykSolve")
	needBig := has("noeBig", "noeGcdBig", "noeXgcdBig", "noeModInvBig", "noePowModBig", "noeIlog2Big", "noeIsPrimeBig", "noePrimeCertBig", "noeCollatzSieve", "noeCollatzRange", "noeCollatzSteps")

	if needStatus {
		b.WriteString(runtimeStatusSource)
	}
	if has("noeMapFn", "noeFilterFn", "noeFoldFn", "noeParMapFn", "noeParRangeFn") {
		b.WriteString(runtimeHOFSource)
	}
	if has("noeNewMap", "noeMapVal", "noeSolveCNF", "noeSimulate") {
		if usesExtendedRuntime(body) || usesDomainExtendedBig(body) {
			// maps holding exact values (Rat, Complex, ...) print them through the extended repr
			b.WriteString(strings.ReplaceAll(runtimeMapSource, "noeRepr(e.", "noeReprX(e."))
		} else {
			b.WriteString(runtimeMapSource)
		}
	}
	if has("noeIlog2(") {
		b.WriteString(runtimeIlog2Source)
	}
	if needBig {
		b.WriteString(runtimeBigIntSource)
	}
	if has("noeXgcdI", "noeModInvI", "noePowModI", "noeXgcdBig", "noeModInvBig", "noePowModBig", "noeGcdBig") {
		b.WriteString(runtimeModArithSource)
	}
	if needCert {
		b.WriteString(runtimeCertSource)
	}
	if has("noeCollatzSteps", "noeCollatzSieve", "noeCollatzRange") {
		b.WriteString(runtimeCollatzSource)
	}
	if has("noeIsPrimeBig", "noePrimeCertBig", "noePrimeGaps") {
		b.WriteString(runtimePrimeSource)
	}
	if has("noeRamseyCNF", "noeSchurCNF", "noeSolveCNF") {
		b.WriteString(runtimeSatSource)
	}
	if has("noeSym", "noeIv", "noePolyEq", "noeVerifySos", "noeBisectRoot", "noeBuckinghamPi", "noeEulerLagrange", "noeLegendre", "noeHamiltonEqs", "noePoisson") {
		b.WriteString(runtimeSymSource)
	}
	if has("noeSimulate") {
		b.WriteString(runtimeSimSource)
	}
	if has("noeGrobner", "noeIdealMem", "noeNullstellensatz", "noeMatDet", "noeMatInv", "noeMatCharpoly", "noeKrawczykSolve", "noeIvFromRatPrec") {
		b.WriteString(runtimeAlgSource)
	}
	return b.String()
}

// usesDomainExtendedBig reports whether the domain runtime needs math/big (runtimeFeatureImports).
func usesDomainExtendedBig(body string) bool {
	for _, m := range []string{"noeBig", "noeGcdBig", "noeXgcdBig", "noeModInvBig", "noePowModBig", "noeIlog2Big",
		"noeIsPrimeBig", "noePrimeCertBig", "noeCollatzSteps", "noeCollatzSieve", "noeCollatzRange", "noeCert", "noeVerifyCert", "noeSym", "noeIv", "noeBuckinghamPi"} {
		if strings.Contains(body, m) {
			return true
		}
	}
	return false
}

const runtimeStatusSource = `
type noeStatus string

func (s noeStatus) noeFmt() string { return string(s) }
func (s noeStatus) noeEq(o any) bool {
	y, ok := o.(noeStatus)
	return ok && s == y
}
`

const runtimeHOFSource = `
func noeMapFn[T, R any](xs []T, f func(T) R) []R {
	out := make([]R, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}

func noeParMapFn[T, R any](xs []T, f func(T) R) []R {
	return noeMapFn(xs, f)
}

func noeParRangeFn[R any](lo, hi int64, f func(int64) R) []R {
	if hi <= lo {
		return []R{}
	}
	out := make([]R, 0, hi-lo)
	for i := lo; i < hi; i++ {
		out = append(out, f(i))
	}
	return out
}

func noeFilterFn[T any](xs []T, f func(T) bool) []T {
	out := make([]T, 0, len(xs))
	for _, x := range xs {
		if f(x) {
			out = append(out, x)
		}
	}
	return out
}

func noeFoldFn[T, A any](xs []T, init A, f func(A, T) A) A {
	acc := init
	for _, x := range xs {
		acc = f(acc, x)
	}
	return acc
}
`

const runtimeMapSource = `
type noeMapEntry[K comparable, V any] struct {
	k K
	v V
}

type noeMapVal[K comparable, V any] struct {
	entries []noeMapEntry[K, V]
	idx     map[K]int
}

func noeNewMap[K comparable, V any]() *noeMapVal[K, V] {
	return &noeMapVal[K, V]{idx: map[K]int{}}
}

func (m *noeMapVal[K, V]) Set(k K, v V) {
	if i, ok := m.idx[k]; ok {
		m.entries[i].v = v
		return
	}
	m.idx[k] = len(m.entries)
	m.entries = append(m.entries, noeMapEntry[K, V]{k: k, v: v})
}

func (m *noeMapVal[K, V]) Get(k K) V {
	i, ok := m.idx[k]
	if !ok {
		noeFail("E_KEY_NOT_FOUND", "map key not found")
	}
	return m.entries[i].v
}

func (m *noeMapVal[K, V]) Len() int64 {
	return int64(len(m.entries))
}

func (m *noeMapVal[K, V]) noeFmt() string {
	var b strings.Builder
	if len(m.entries) == 0 {
		return "#{}"
	}
	b.WriteString("#{ ")
	for i, e := range m.entries {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(noeRepr(e.k))
		b.WriteString(": ")
		b.WriteString(noeRepr(e.v))
	}
	b.WriteString(" }")
	return b.String()
}

func (m *noeMapVal[K, V]) noeEq(o any) bool {
	y, ok := o.(*noeMapVal[K, V])
	if !ok || len(m.entries) != len(y.entries) {
		return false
	}
	for _, e := range m.entries {
		yi, exists := y.idx[e.k]
		if !exists || !noeEq(e.v, y.entries[yi].v) {
			return false
		}
	}
	return true
}
`

const runtimeIlog2Source = `
func noeIlog2(n int64) int64 {
	if n <= 0 {
		noeFail("E_RUNTIME_DOMAIN", "ilog2() requires a positive integer")
	}
	var r int64
	for n >>= 1; n > 0; n >>= 1 {
		r++
	}
	return r
}
`

const runtimeBigIntSource = `
func noeBigI(n int64) *noebig.Int { return noebig.NewInt(n) }

func noeBigStr(s string) *noebig.Int {
	z, ok := new(noebig.Int).SetString(s, 0)
	if !ok {
		noeFail("E_RUNTIME_PARSE", "bad big integer literal "+s)
	}
	return z
}

func noeBigAdd(a, b *noebig.Int) *noebig.Int { return new(noebig.Int).Add(a, b) }
func noeBigSub(a, b *noebig.Int) *noebig.Int { return new(noebig.Int).Sub(a, b) }
func noeBigMul(a, b *noebig.Int) *noebig.Int { return new(noebig.Int).Mul(a, b) }
func noeBigNeg(a *noebig.Int) *noebig.Int    { return new(noebig.Int).Neg(a) }
func noeBigAbs(a *noebig.Int) *noebig.Int    { return new(noebig.Int).Abs(a) }

func noeBigMod(a, b *noebig.Int) *noebig.Int {
	if b.Sign() == 0 {
		noeFail("E_DIV_ZERO", "modulo by zero")
	}
	return new(noebig.Int).Rem(a, b)
}

func noeBigPow(a, b *noebig.Int) *noebig.Int {
	if b.Sign() < 0 {
		noeFail("E_RUNTIME_DOMAIN", "negative integer exponent")
	}
	return new(noebig.Int).Exp(a, b, nil)
}

func noeBigDivRat(a, b *noebig.Int) *noebig.Rat {
	if b.Sign() == 0 {
		noeFail("E_DIV_ZERO", "division by zero")
	}
	return new(noebig.Rat).SetFrac(a, b)
}

func noeBigCmp(a, b *noebig.Int) int { return a.Cmp(b) }

func noeIlog2Big(n *noebig.Int) int64 {
	if n.Sign() <= 0 {
		noeFail("E_RUNTIME_DOMAIN", "ilog2() requires a positive integer")
	}
	return int64(n.BitLen() - 1)
}
`

const runtimeModArithSource = `
func noeGcdBig(a, b *noebig.Int) *noebig.Int {
	aa := new(noebig.Int).Abs(a)
	bb := new(noebig.Int).Abs(b)
	return new(noebig.Int).GCD(nil, nil, aa, bb)
}

func noeXgcdI(a, b int64) (int64, int64, int64) {
	g, x, y := noeXgcdBig(noebig.NewInt(a), noebig.NewInt(b))
	if !g.IsInt64() || !x.IsInt64() || !y.IsInt64() {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return g.Int64(), x.Int64(), y.Int64()
}

func noeXgcdBig(a, b *noebig.Int) (*noebig.Int, *noebig.Int, *noebig.Int) {
	oldR, r := new(noebig.Int).Set(a), new(noebig.Int).Set(b)
	oldS, s := noebig.NewInt(1), noebig.NewInt(0)
	oldT, t := noebig.NewInt(0), noebig.NewInt(1)
	q := new(noebig.Int)
	tmp := new(noebig.Int)
	for r.Sign() != 0 {
		q.Quo(oldR, r)
		tmp.Mul(q, r)
		oldR, r = r, new(noebig.Int).Sub(oldR, tmp)
		tmp.Mul(q, s)
		oldS, s = s, new(noebig.Int).Sub(oldS, tmp)
		tmp.Mul(q, t)
		oldT, t = t, new(noebig.Int).Sub(oldT, tmp)
	}
	if oldR.Sign() < 0 {
		oldR.Neg(oldR)
		oldS.Neg(oldS)
		oldT.Neg(oldT)
	}
	return oldR, oldS, oldT
}

func noeModInvBig(a, m *noebig.Int) *noebig.Int {
	if m.Sign() <= 0 {
		noeFail("E_RUNTIME_DOMAIN", "mod_inv modulus must be positive")
	}
	z := new(noebig.Int).ModInverse(a, m)
	if z == nil {
		noeFail("E_RUNTIME_DOMAIN", "mod_inv does not exist")
	}
	return z
}

func noeModInvI(a, m int64) int64 {
	z := noeModInvBig(noebig.NewInt(a), noebig.NewInt(m))
	if !z.IsInt64() {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return z.Int64()
}

func noePowModBig(a, e, m *noebig.Int) *noebig.Int {
	if m.Sign() <= 0 || e.Sign() < 0 {
		noeFail("E_RUNTIME_DOMAIN", "pow_mod requires e >= 0 and m > 0")
	}
	return new(noebig.Int).Exp(a, e, m)
}

func noePowModI(a, e, m int64) int64 {
	z := noePowModBig(noebig.NewInt(a), noebig.NewInt(e), noebig.NewInt(m))
	if !z.IsInt64() {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return z.Int64()
}
`

const runtimeCertSource = `
type noeCollatzRule struct {
	k       int
	residue int64
	steps   int
	a       *noebig.Int
	b       *noebig.Int
}

type noeCert struct {
	kind          string
	verify        func() bool
	collatzK      int
	collatzRules  []noeCollatzRule
	collatzLo     int64
	collatzHi     int64
	collatzMaxSt  int64
	collatzMaxStN int64
	collatzMaxPk  int64
	collatzMaxPkN int64
	primeN        *noebig.Int
	primeStatus   string
}

func (c noeCert) noeFmt() string { return "Cert(" + c.kind + ")" }
func (c noeCert) noeEq(o any) bool {
	y, ok := o.(noeCert)
	return ok && c.kind == y.kind
}

func noeVerifyCert(c noeCert) bool {
	if c.verify != nil {
		return c.verify()
	}
	switch c.kind {
	case "collatz_sieve":
		if c.collatzK < 1 || c.collatzK > 20 || len(c.collatzRules) == 0 {
			return false
		}
		one := noebig.NewInt(1)
		two := noebig.NewInt(2)
		three := noebig.NewInt(3)
		mod := new(noebig.Int).Lsh(one, uint(c.collatzK))
		for _, r := range c.collatzRules {
			if r.k != c.collatzK || r.steps < 1 {
				return false
			}
			a := new(noebig.Int).Set(mod)
			b := noebig.NewInt(r.residue)
			for s := 0; s < r.steps; s++ {
				if a.Bit(0) != 0 {
					return false
				}
				if b.Bit(0) == 0 {
					a.Rsh(a, 1)
					b.Rsh(b, 1)
				} else {
					a.Mul(a, three)
					b.Mul(b, three)
					b.Add(b, one)
				}
			}
			if a.Cmp(r.a) != 0 || b.Cmp(r.b) != 0 {
				return false
			}
			if a.Cmp(mod) >= 0 {
				return false
			}
			rb := noebig.NewInt(r.residue)
			if rb.Cmp(two) >= 0 {
				if b.Cmp(rb) >= 0 {
					return false
				}
			} else {
				if new(noebig.Int).Add(a, b).Cmp(new(noebig.Int).Add(mod, rb)) >= 0 {
					return false
				}
			}
		}
		return true
	case "collatz_range":
		if c.collatzLo < 1 || c.collatzHi < c.collatzLo {
			return false
		}
		st, _ := noeCollatzCalc(c.collatzMaxStN)
		_, pk := noeCollatzCalc(c.collatzMaxPkN)
		return st == c.collatzMaxSt && pk == c.collatzMaxPk &&
			c.collatzMaxStN >= c.collatzLo && c.collatzMaxStN <= c.collatzHi &&
			c.collatzMaxPkN >= c.collatzLo && c.collatzMaxPkN <= c.collatzHi
	case "prime":
		if c.primeN == nil || c.primeN.Sign() <= 0 {
			return false
		}
		if c.primeStatus == "PROVED_PRIME" {
			return c.primeN.IsUint64() && noeDetMR64(c.primeN.Uint64())
		}
		if c.primeStatus == "COMPOSITE" {
			if c.primeN.Cmp(noebig.NewInt(2)) < 0 {
				return true
			}
			return !c.primeN.ProbablyPrime(0)
		}
		return c.primeStatus == "PROBABILISTIC_PRIME" && c.primeN.ProbablyPrime(0)
	}
	return false
}

func noeCollatzCalc(n int64) (int64, int64) {
	if n < 1 {
		noeFail("E_RUNTIME_DOMAIN", "collatz requires n >= 1")
	}
	cur := noebig.NewInt(n)
	peak := noebig.NewInt(n)
	one := noebig.NewInt(1)
	three := noebig.NewInt(3)
	var steps int64
	for cur.Cmp(one) != 0 {
		if cur.Bit(0) == 0 {
			cur.Rsh(cur, 1)
		} else {
			cur.Mul(cur, three)
			cur.Add(cur, one)
			if cur.Cmp(peak) > 0 {
				peak.Set(cur)
			}
		}
		steps++
	}
	if !peak.IsInt64() {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return steps, peak.Int64()
}

func noeDetMR64(n uint64) bool {
	if n < 2 {
		return false
	}
	small := []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
	for _, p := range small {
		if n == p {
			return true
		}
		if n%p == 0 {
			return false
		}
	}
	nb := new(noebig.Int).SetUint64(n)
	nm1 := new(noebig.Int).SetUint64(n - 1)
	d := new(noebig.Int).Set(nm1)
	s := 0
	for d.Bit(0) == 0 {
		d.Rsh(d, 1)
		s++
	}
	one := noebig.NewInt(1)
	// Deterministic bases for all n < 2^64 (Sinclair 2011).
	bases := []uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022}
	for _, a := range bases {
		if a%n == 0 {
			continue
		}
		x := new(noebig.Int).Exp(new(noebig.Int).SetUint64(a%n), d, nb)
		if x.Cmp(one) == 0 || x.Cmp(nm1) == 0 {
			continue
		}
		comp := true
		for r := 1; r < s; r++ {
			x.Mul(x, x)
			x.Mod(x, nb)
			if x.Cmp(nm1) == 0 {
				comp = false
				break
			}
		}
		if comp {
			return false
		}
	}
	return true
}
`

const runtimeCollatzSource = `
type noeCollatzStepsRec struct {
	steps int64
	peak  int64
}

func (r noeCollatzStepsRec) noeFmt() string {
	return "{ steps: " + strconv.FormatInt(r.steps, 10) + ", peak: " + strconv.FormatInt(r.peak, 10) + " }"
}

func noeCollatzSteps(n int64) noeCollatzStepsRec {
	st, pk := noeCollatzCalc(n)
	return noeCollatzStepsRec{steps: st, peak: pk}
}

type noeCollatzSieveRec struct {
	k                int64
	rule_count       int64
	covered_residues int64
	total_residues   int64
	rules            []string
	status           noeStatus
	cert             noeCert
}

func (r noeCollatzSieveRec) noeFmt() string {
	return "{ k: " + strconv.FormatInt(r.k, 10) + ", rule_count: " + strconv.FormatInt(r.rule_count, 10) + " }"
}

func noeCollatzSieve(k64 int64) noeCollatzSieveRec {
	if k64 < 1 || k64 > 20 {
		noeFail("E_RUNTIME_DOMAIN", "collatz_sieve k must be in [1, 20]")
	}
	k := int(k64)
	one := noebig.NewInt(1)
	two := noebig.NewInt(2)
	three := noebig.NewInt(3)
	mod := new(noebig.Int).Lsh(one, uint(k))
	total := int64(1) << uint(k)
	var ruleStrs []string
	var rules []noeCollatzRule
	for r := int64(0); r < total; r++ {
		rBig := noebig.NewInt(r)
		a := new(noebig.Int).Set(mod)
		b := noebig.NewInt(r)
		steps := 0
		for a.Bit(0) == 0 {
			if b.Bit(0) == 0 {
				a.Rsh(a, 1)
				b.Rsh(b, 1)
			} else {
				a.Mul(a, three)
				b.Mul(b, three)
				b.Add(b, one)
			}
			steps++
			contracted := false
			if a.Cmp(mod) < 0 {
				if rBig.Cmp(two) >= 0 {
					contracted = b.Cmp(rBig) < 0
				} else {
					contracted = new(noebig.Int).Add(a, b).Cmp(new(noebig.Int).Add(mod, rBig)) < 0
				}
			}
			if contracted {
				rules = append(rules, noeCollatzRule{k: k, residue: r, steps: steps, a: new(noebig.Int).Set(a), b: new(noebig.Int).Set(b)})
				ruleStrs = append(ruleStrs, "n = 2^"+strconv.Itoa(k)+"*t + "+strconv.FormatInt(r, 10)+" (n >= 2) -> "+a.String()+"*t + "+b.String()+" < n in "+strconv.Itoa(steps)+" steps")
				break
			}
		}
	}
	return noeCollatzSieveRec{
		k:                k64,
		rule_count:       int64(len(rules)),
		covered_residues: int64(len(rules)),
		total_residues:   total,
		rules:            ruleStrs,
		status:           noeStatus("BOUNDED"),
		cert:             noeCert{kind: "collatz_sieve", collatzK: k, collatzRules: rules},
	}
}

type noeCollatzRangeRec struct {
	lo          int64
	hi          int64
	max_steps   int64
	max_steps_n int64
	max_peak    int64
	max_peak_n  int64
	status      noeStatus
	cert        noeCert
}

func (r noeCollatzRangeRec) noeFmt() string {
	return "{ lo: " + strconv.FormatInt(r.lo, 10) + ", hi: " + strconv.FormatInt(r.hi, 10) + " }"
}

func noeCollatzRange(lo, hi int64) noeCollatzRangeRec {
	if lo < 1 || hi < lo {
		noeFail("E_RUNTIME_DOMAIN", "collatz_range requires 1 <= lo <= hi")
	}
	var maxSteps, maxStepsN, maxPeak, maxPeakN int64
	maxStepsN = lo
	maxPeakN = lo
	maxPeak = lo
	// Fast int64 loop with overflow fallback to big.Int.
	for n := lo; n <= hi; n++ {
		cur := uint64(n)
		peak := cur
		var steps int64
		overflow := false
		for cur != 1 {
			if cur&1 == 0 {
				cur >>= 1
			} else {
				if cur > (^uint64(0)-1)/3 {
					overflow = true
					break
				}
				cur = 3*cur + 1
				if cur > peak {
					peak = cur
				}
			}
			steps++
		}
		var pk int64
		if overflow {
			steps, pk = noeCollatzCalc(n)
		} else {
			if peak > math.MaxInt64 {
				noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
			}
			pk = int64(peak)
		}
		if steps > maxSteps {
			maxSteps = steps
			maxStepsN = n
		}
		if pk > maxPeak {
			maxPeak = pk
			maxPeakN = n
		}
	}
	return noeCollatzRangeRec{
		lo:          lo,
		hi:          hi,
		max_steps:   maxSteps,
		max_steps_n: maxStepsN,
		max_peak:    maxPeak,
		max_peak_n:  maxPeakN,
		status:      noeStatus("BOUNDED"),
		cert: noeCert{
			kind:          "collatz_range",
			collatzLo:     lo,
			collatzHi:     hi,
			collatzMaxSt:  maxSteps,
			collatzMaxStN: maxStepsN,
			collatzMaxPk:  maxPeak,
			collatzMaxPkN: maxPeakN,
		},
	}
}
`

const runtimePrimeSource = `
type noeIsPrimeRec struct {
	status string
	cert   noeCert
}

func (r noeIsPrimeRec) noeFmt() string {
	return "{ status: " + strconv.Quote(r.status) + " }"
}

type noePrimeCertRec struct {
	status       noeStatus
	prime_status string
	cert         noeCert
}

func (r noePrimeCertRec) noeFmt() string {
	return "{ status: " + string(r.status) + ", prime_status: " + strconv.Quote(r.prime_status) + " }"
}

type noePrimeGapsRec struct {
	count     int64
	max_gap   int64
	gap_start int64
	gap_end   int64
}

func (r noePrimeGapsRec) noeFmt() string {
	return "{ count: " + strconv.FormatInt(r.count, 10) + ", max_gap: " + strconv.FormatInt(r.max_gap, 10) + " }"
}

func noeClassifyPrime(n *noebig.Int) (string, noeStatus) {
	if n.Sign() <= 0 || n.Cmp(noebig.NewInt(2)) < 0 {
		return "COMPOSITE", noeStatus("REFUTED")
	}
	if n.IsUint64() {
		if noeDetMR64(n.Uint64()) {
			return "PROVED_PRIME", noeStatus("PROVED")
		}
		return "COMPOSITE", noeStatus("REFUTED")
	}
	// Go's big.Int.ProbablyPrime(0) runs Baillie-PSW (BPSW) for n >= 2^64.
	if n.ProbablyPrime(0) {
		return "PROBABILISTIC_PRIME", noeStatus("UNKNOWN")
	}
	return "COMPOSITE", noeStatus("REFUTED")
}

func noeIsPrimeBig(n *noebig.Int) noeIsPrimeRec {
	ps, _ := noeClassifyPrime(n)
	return noeIsPrimeRec{
		status: ps,
		cert:   noeCert{kind: "prime", primeN: new(noebig.Int).Set(n), primeStatus: ps},
	}
}

func noePrimeCertBig(n *noebig.Int) noePrimeCertRec {
	ps, st := noeClassifyPrime(n)
	return noePrimeCertRec{
		status:       st,
		prime_status: ps,
		cert:         noeCert{kind: "prime", primeN: new(noebig.Int).Set(n), primeStatus: ps},
	}
}

func noePrimeGaps(lo, hi int64) noePrimeGapsRec {
	if lo < 2 {
		lo = 2
	}
	if hi < lo {
		return noePrimeGapsRec{}
	}
	// Sieve of Eratosthenes up to hi.
	comp := make([]bool, hi+1)
	for p := int64(2); p*p <= hi; p++ {
		if !comp[p] {
			for m := p * p; m <= hi; m += p {
				comp[m] = true
			}
		}
	}
	var count, maxGap, gapStart, gapEnd, prev int64
	for n := lo; n <= hi; n++ {
		if !comp[n] {
			count++
			if prev > 0 {
				gap := n - prev
				if gap > maxGap {
					maxGap = gap
					gapStart = prev
					gapEnd = n
				}
			}
			prev = n
		}
	}
	return noePrimeGapsRec{count: count, max_gap: maxGap, gap_start: gapStart, gap_end: gapEnd}
}
`

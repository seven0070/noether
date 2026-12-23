package codegen

// runtimeFeatureImports replaces runtimeImports for programs that use exact Rat, Complex or
// Qty values; the extra aliased imports can never collide with user identifiers because
// every user identifier starting with "noe" is mangled.
const runtimeFeatureImports = `import (
	"bufio"
	"math"
	noebig "math/big"
	noecmplx "math/cmplx"
	"os"
	"reflect"
	"strconv"
	"strings"
	"unicode/utf8"
)
`

// runtimeFeatureSource is appended (after runtimeSource) only when the generated program uses
// Rat, Complex or Qty values. Programs that do not use them keep byte-identical Go output.
//
// Semantics mirror the reference interpreter value by value:
//   - Rat is an immutable *big.Rat (every operation allocates; operands are never mutated).
//   - Complex[Rat] is the interpreter's exact ComplexRat; Complex[Float] is ComplexFloat
//     (binary64 pair; product/sum formulas copied from internal/num so results are bit-identical,
//     division/pow/exp/sqrt go through Go's complex128 runtime exactly like the interpreter).
//   - Qty keeps a dynamic magnitude (int64 | *big.Rat | float64) in SI base units plus the
//     display tag (unit label, display scale) the interpreter would print; the dimension itself
//     was already checked statically, so only its canonical string travels at runtime.
const runtimeFeatureSource = `
// ---- extended runtime: exact Rat / Complex / Qty (stdlib only) ----

type noeEqer interface{ noeEq(o any) bool }

func noeFailT[T any](code, msg string) T {
	noeFail(code, msg)
	var z T
	return z
}

func noeReprX(v any) string {
	switch x := v.(type) {
	case *noebig.Rat:
		return x.RatString()
	case noeFormatter:
		return x.noeFmt()
	}
	if rv := reflect.ValueOf(v); rv.Kind() == reflect.Slice {
		parts := make([]string, rv.Len())
		for i := range parts {
			parts[i] = noeReprX(rv.Index(i).Interface())
		}
		return "[" + strings.Join(parts, ", ") + "]"
	}
	return noeRepr(v)
}

func noeDispX(v any) string {
	if s, ok := v.(string); ok {
		return s
	}
	return noeReprX(v)
}

func noeEqX(a, b any) bool {
	switch x := a.(type) {
	case *noebig.Rat:
		y, ok := b.(*noebig.Rat)
		return ok && x.Cmp(y) == 0
	case noeEqer:
		return x.noeEq(b)
	}
	ra, rb := reflect.ValueOf(a), reflect.ValueOf(b)
	if ra.Kind() == reflect.Slice && rb.Kind() == reflect.Slice {
		if ra.Len() != rb.Len() {
			return false
		}
		for i := 0; i < ra.Len(); i++ {
			if !noeEqX(ra.Index(i).Interface(), rb.Index(i).Interface()) {
				return false
			}
		}
		return true
	}
	return reflect.DeepEqual(a, b)
}

func noeAssertEqX(a, b any, msg string) {
	if !noeEqX(a, b) {
		noeFail("E_RUNTIME_ASSERT", "assert_eq failed: got "+noeReprX(a)+", want "+noeReprX(b)+msg)
	}
}

// ---- exact Rat ----

func noeRatI(x int64) *noebig.Rat { return noebig.NewRat(x, 1) }

func noeRatLit(s string) *noebig.Rat {
	r, ok := new(noebig.Rat).SetString(s)
	if !ok {
		panic("noether: bad rational literal " + s)
	}
	return r
}

func noeRStr(r *noebig.Rat) string        { return r.RatString() }
func noeRAdd(a, b *noebig.Rat) *noebig.Rat { return new(noebig.Rat).Add(a, b) }
func noeRSub(a, b *noebig.Rat) *noebig.Rat { return new(noebig.Rat).Sub(a, b) }
func noeRMul(a, b *noebig.Rat) *noebig.Rat { return new(noebig.Rat).Mul(a, b) }
func noeRNeg(a *noebig.Rat) *noebig.Rat    { return new(noebig.Rat).Neg(a) }
func noeRAbs(a *noebig.Rat) *noebig.Rat    { return new(noebig.Rat).Abs(a) }

func noeRDiv(a, b *noebig.Rat) *noebig.Rat {
	if b.Sign() == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	return new(noebig.Rat).Quo(a, b)
}

// noeRDivI is Noether's Int / Int: always an exact Rat.
func noeRDivI(a, b int64) *noebig.Rat {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	return noebig.NewRat(a, b)
}

func noeRMin(a, b *noebig.Rat) *noebig.Rat {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func noeRMax(a, b *noebig.Rat) *noebig.Rat {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func noeRCheckPow(base *noebig.Int, absExp *noebig.Int) {
	if absExp.Sign() <= 0 || base.Sign() == 0 || (base.IsInt64() && (base.Int64() == 1 || base.Int64() == -1)) {
		return
	}
	if !absExp.IsInt64() || absExp.Int64() > 1000000 {
		noeFail("E_STEP_LIMIT", "integer exponentiation exceeds maximum bit length (1_000_000)")
	}
	bb := int64(base.BitLen() - 1)
	if bb < 1 {
		bb = 1
	}
	if absExp.Int64() > 1000000/bb {
		noeFail("E_STEP_LIMIT", "integer exponentiation exceeds maximum bit length (1_000_000)")
	}
}

func noeRPowInt(a *noebig.Rat, n int64) *noebig.Rat {
	if n == 0 {
		return noebig.NewRat(1, 1)
	}
	if a.Sign() == 0 {
		if n < 0 {
			noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
		}
		return noebig.NewRat(0, 1)
	}
	nm, dn := a.Num(), a.Denom()
	if dn.IsInt64() && dn.Int64() == 1 && nm.IsInt64() {
		if nm.Int64() == 1 {
			return noebig.NewRat(1, 1)
		}
		if nm.Int64() == -1 {
			if n&1 == 0 {
				return noebig.NewRat(1, 1)
			}
			return noebig.NewRat(-1, 1)
		}
	}
	if n > 1000000 || n < -1000000 {
		noeFail("E_STEP_LIMIT", "exponent exceeds the supported limit")
	}
	an := n
	if an < 0 {
		an = -an
	}
	if nm.BitLen() > 1 && int64(nm.BitLen()-1) > 16000000/an {
		noeFail("E_STEP_LIMIT", "numerator bit length exceeds the supported limit")
	}
	if dn.BitLen() > 1 && int64(dn.BitLen()-1) > 16000000/an {
		noeFail("E_STEP_LIMIT", "denominator bit length exceeds the supported limit")
	}
	bn := noebig.NewInt(an)
	pn := new(noebig.Int).Exp(nm, bn, nil)
	pd := new(noebig.Int).Exp(dn, bn, nil)
	if n < 0 {
		pn, pd = pd, pn
	}
	return new(noebig.Rat).SetFrac(pn, pd)
}

// noeRPow is Rat ^ Rat: only integral exponents are exact (as in the interpreter).
func noeRPow(a, e *noebig.Rat) *noebig.Rat {
	if !e.IsInt() {
		noeFail("E_RUNTIME_DOMAIN", "fractional exponent requires interval or float")
	}
	abs := new(noebig.Int).Abs(e.Num())
	noeRCheckPow(a.Num(), abs)
	noeRCheckPow(a.Denom(), abs)
	if !e.Num().IsInt64() {
		noeFail("E_RUNTIME_DOMAIN", "exponent too large")
	}
	return noeRPowInt(a, e.Num().Int64())
}

func noeBigToI(z *noebig.Int) int64 {
	if !z.IsInt64() {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return z.Int64()
}

func noeRFloor(a *noebig.Rat) int64 {
	q, r := new(noebig.Int).QuoRem(a.Num(), a.Denom(), new(noebig.Int))
	if r.Sign() < 0 {
		q.Sub(q, noebig.NewInt(1))
	}
	return noeBigToI(q)
}

func noeRCeil(a *noebig.Rat) int64 {
	q, r := new(noebig.Int).QuoRem(a.Num(), a.Denom(), new(noebig.Int))
	if r.Sign() > 0 {
		q.Add(q, noebig.NewInt(1))
	}
	return noeBigToI(q)
}

func noeRTrunc(a *noebig.Rat) int64 {
	return noeBigToI(new(noebig.Int).Quo(a.Num(), a.Denom()))
}

func noeRNum(a *noebig.Rat) int64 { return noeBigToI(a.Num()) }
func noeRDen(a *noebig.Rat) int64 { return noeBigToI(a.Denom()) }

func noeRToF(a *noebig.Rat) float64 {
	f, _ := a.Float64()
	return f
}

// ---- exact Complex (ComplexRat) ----

type noeCx struct{ re, im *noebig.Rat }

func noeCxMk(re, im *noebig.Rat) noeCx { return noeCx{re, im} }
func noeCxLift(r *noebig.Rat) noeCx    { return noeCx{r, new(noebig.Rat)} }

func (z noeCx) noeFmt() string {
	if z.im.Sign() == 0 {
		return z.re.RatString()
	}
	if z.re.Sign() == 0 {
		return z.im.RatString() + "i"
	}
	if z.im.Sign() > 0 {
		return z.re.RatString() + "+" + z.im.RatString() + "i"
	}
	return z.re.RatString() + z.im.RatString() + "i"
}

func (z noeCx) noeEq(o any) bool {
	y, ok := o.(noeCx)
	return ok && z.re.Cmp(y.re) == 0 && z.im.Cmp(y.im) == 0
}

func noeCxAdd(a, b noeCx) noeCx { return noeCx{noeRAdd(a.re, b.re), noeRAdd(a.im, b.im)} }
func noeCxSub(a, b noeCx) noeCx { return noeCx{noeRSub(a.re, b.re), noeRSub(a.im, b.im)} }

func noeCxMul(a, b noeCx) noeCx {
	return noeCx{
		noeRSub(noeRMul(a.re, b.re), noeRMul(a.im, b.im)),
		noeRAdd(noeRMul(a.re, b.im), noeRMul(a.im, b.re)),
	}
}

func noeCxAbs2(a noeCx) *noebig.Rat { return noeRAdd(noeRMul(a.re, a.re), noeRMul(a.im, a.im)) }
func noeCxConj(a noeCx) noeCx       { return noeCx{a.re, noeRNeg(a.im)} }
func noeCxEq(a, b noeCx) bool       { return a.noeEq(b) }

func noeCxDiv(a, b noeCx) noeCx {
	den := noeCxAbs2(b)
	if den.Sign() == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	reNum := noeRAdd(noeRMul(a.re, b.re), noeRMul(a.im, b.im))
	imNum := noeRSub(noeRMul(a.im, b.re), noeRMul(a.re, b.im))
	return noeCx{noeRDiv(reNum, den), noeRDiv(imNum, den)}
}

func noeCxPowInt(a noeCx, n int64) noeCx {
	one := noeCx{noebig.NewRat(1, 1), new(noebig.Rat)}
	if n == 0 {
		return one
	}
	if n > 1000000 || n < -1000000 {
		noeFail("E_RUNTIME_DIV_ZERO", "exponent exceeds the supported limit")
	}
	x := a
	if n < 0 {
		if x.re.Sign() == 0 && x.im.Sign() == 0 {
			noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
		}
		x = noeCxDiv(one, x)
		n = -n
	}
	if x.re.Sign() == 0 && x.im.Sign() == 0 {
		return noeCx{new(noebig.Rat), new(noebig.Rat)}
	}
	res := one
	base := x
	e := n
	for e > 0 {
		if e&1 == 1 {
			res = noeCxMul(res, base)
		}
		e >>= 1
		if e > 0 {
			base = noeCxMul(base, base)
		}
	}
	return res
}

// ---- Complex[Float] (ComplexFloat) ----

type noeCf struct{ re, im float64 }

func noeCfMk(re, im float64) noeCf { return noeCf{re, im} }

func (z noeCf) noeFmt() string {
	if z.im == 0 {
		return strconv.FormatFloat(z.re, 'g', -1, 64)
	}
	if z.re == 0 {
		return strconv.FormatFloat(z.im, 'g', -1, 64) + "i"
	}
	if z.im > 0 || math.IsNaN(z.im) {
		return strconv.FormatFloat(z.re, 'g', -1, 64) + "+" + strconv.FormatFloat(z.im, 'g', -1, 64) + "i"
	}
	return strconv.FormatFloat(z.re, 'g', -1, 64) + strconv.FormatFloat(z.im, 'g', -1, 64) + "i"
}

func (z noeCf) noeEq(o any) bool {
	y, ok := o.(noeCf)
	return ok && z.re == y.re && z.im == y.im
}

func noeCfAdd(a, b noeCf) noeCf { return noeCf{a.re + b.re, a.im + b.im} }
func noeCfSub(a, b noeCf) noeCf { return noeCf{a.re - b.re, a.im - b.im} }

// The explicit float64(...) conversions forbid FMA fusion so the result stays bit-identical to
// the interpreter's ComplexFloat.Mul on every architecture.
func noeCfMul(a, b noeCf) noeCf {
	return noeCf{
		float64(a.re*b.re) - float64(a.im*b.im),
		float64(a.re*b.im) + float64(a.im*b.re),
	}
}

func noeCfDiv(a, b noeCf) noeCf {
	if b.re == 0 && b.im == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	q := complex(a.re, a.im) / complex(b.re, b.im)
	return noeCf{real(q), imag(q)}
}

func noeCfConj(a noeCf) noeCf { return noeCf{a.re, -a.im} }
func noeCfAbs2(a noeCf) float64 {
	return float64(a.re*a.re) + float64(a.im*a.im)
}
func noeCfAbs(a noeCf) float64 { return math.Hypot(a.re, a.im) }
func noeCfArg(a noeCf) float64 { return math.Atan2(a.im, a.re) }

func noeCfExp(a noeCf) noeCf {
	e := noecmplx.Exp(complex(a.re, a.im))
	return noeCf{real(e), imag(e)}
}

func noeCfSqrt(a noeCf) noeCf {
	s := noecmplx.Sqrt(complex(a.re, a.im))
	return noeCf{real(s), imag(s)}
}

func noeCfPow(a, b noeCf) noeCf {
	p := noecmplx.Pow(complex(a.re, a.im), complex(b.re, b.im))
	return noeCf{real(p), imag(p)}
}

func noeCfPowInt(a noeCf, n int64) noeCf {
	if n == 0 {
		return noeCf{1, 0}
	}
	base := a
	var e uint64
	if n < 0 {
		if a.re == 0 && a.im == 0 {
			noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
		}
		base = noeCfDiv(noeCf{1, 0}, a)
		if n == math.MinInt64 {
			e = 1 << 63
		} else {
			e = uint64(-n)
		}
	} else {
		e = uint64(n)
	}
	res := noeCf{1, 0}
	for e > 0 {
		if e&1 == 1 {
			res = noeCfMul(res, base)
		}
		e >>= 1
		if e > 0 {
			base = noeCfMul(base, base)
		}
	}
	return res
}

// ---- dynamic numeric magnitudes (Qty): int64 | *big.Rat | float64 ----

func noeNStr(v any) string {
	switch x := v.(type) {
	case int64:
		return strconv.FormatInt(x, 10)
	case *noebig.Rat:
		return x.RatString()
	case float64:
		return noeFmtF(x)
	}
	return "<unsupported>"
}

func noeNRat(v any) (*noebig.Rat, bool) {
	switch x := v.(type) {
	case int64:
		return noebig.NewRat(x, 1), true
	case *noebig.Rat:
		return x, true
	}
	return nil, false
}

const noePromo = "cannot mix Float with exact Int/Rat magnitudes; convert explicitly with to_float()"

func noeNArith(op string, a, b any) any {
	af, aF := a.(float64)
	bf, bF := b.(float64)
	if aF || bF {
		if aF && bF {
			switch op {
			case "+":
				return af + bf
			case "-":
				return af - bf
			case "*":
				return float64(af * bf)
			case "/":
				return noeDivF(af, bf)
			case "%":
				return noeModF(af, bf)
			case "^":
				return math.Pow(af, bf)
			}
		}
		if aF && op == "^" {
			if bi, ok := b.(int64); ok {
				return math.Pow(af, float64(bi))
			}
		}
		noeFail("E_PROMO_UNCERTIFIED", noePromo)
	}
	ai, aI := a.(int64)
	bi, bI := b.(int64)
	if aI && bI {
		switch op {
		case "+":
			return noeAddI(ai, bi)
		case "-":
			return noeSubI(ai, bi)
		case "*":
			return noeMulI(ai, bi)
		case "/":
			return noeRDivI(ai, bi)
		case "%":
			return noeModI(ai, bi)
		case "^":
			if bi >= 0 {
				return noePowI(ai, bi)
			}
			return noeRPow(noeRatI(ai), noeRatI(bi))
		}
	}
	ar, aok := noeNRat(a)
	br, bok := noeNRat(b)
	if aok && bok {
		switch op {
		case "+":
			return noeRAdd(ar, br)
		case "-":
			return noeRSub(ar, br)
		case "*":
			return noeRMul(ar, br)
		case "/":
			return noeRDiv(ar, br)
		case "^":
			return noeRPow(ar, br)
		}
	}
	noeFail("E_TYPE_MISMATCH", "operator "+op+" not supported for these magnitudes")
	return nil
}

func noeNCmp(a, b any) int {
	af, aF := a.(float64)
	bf, bF := b.(float64)
	if aF || bF {
		if !(aF && bF) {
			noeFail("E_PROMO_UNCERTIFIED", noePromo)
		}
		switch {
		case af < bf:
			return -1
		case af > bf:
			return 1
		}
		return 0
	}
	ar, aok := noeNRat(a)
	br, bok := noeNRat(b)
	if !aok || !bok {
		noeFail("E_TYPE_MISMATCH", "cannot compare these magnitudes")
	}
	return ar.Cmp(br)
}

func noeNNeg(a any) any {
	switch x := a.(type) {
	case int64:
		return noeNegI(x)
	case *noebig.Rat:
		return noeRNeg(x)
	case float64:
		return -x
	}
	noeFail("E_TYPE_MISMATCH", "unary - not supported for this magnitude")
	return nil
}

func noeNAbs(a any) any {
	switch x := a.(type) {
	case int64:
		return noeAbsI(x)
	case *noebig.Rat:
		return noeRAbs(x)
	case float64:
		return math.Abs(x)
	}
	noeFail("E_TYPE_MISMATCH", "abs() not supported for this magnitude")
	return nil
}

// ---- Qty ----

// noeQty is a scalar quantity. M is the magnitude in SI base units, D the canonical dimension
// string, U the unit label of its last literal / conversion ("" after arithmetic) and S the
// display scale set by 'to [unit]' (nil otherwise) — exactly the display state of the interpreter.
type noeQty struct {
	M any
	D string
	U string
	S *noebig.Rat
}

func (q noeQty) noeFmt() string {
	shown := q.M
	if q.S != nil && q.S.Sign() != 0 && q.S.Cmp(noebig.NewRat(1, 1)) != 0 {
		inv := new(noebig.Rat).Inv(q.S)
		switch m := q.M.(type) {
		case int64:
			shown = noeRMul(noeRatI(m), inv)
		case *noebig.Rat:
			shown = noeRMul(m, inv)
		case float64:
			sf, _ := inv.Float64()
			shown = float64(m * sf)
		}
	}
	mag := noeNStr(shown)
	if q.U != "" {
		return mag + " [" + q.U + "]"
	}
	if q.D == "1" || q.D == "" {
		return mag
	}
	return mag + " [" + q.D + "]"
}

func (q noeQty) noeEq(o any) bool {
	y, ok := o.(noeQty)
	return ok && q.D == y.D && noeNCmp(q.M, y.M) == 0
}

func noeQTo(q noeQty, label string, scale *noebig.Rat) noeQty {
	return noeQty{M: q.M, D: q.D, U: label, S: scale}
}

func noeQNeg(q noeQty) noeQty { return noeQty{M: noeNNeg(q.M), D: q.D, U: q.U} }
func noeQAbs(q noeQty) noeQty { return noeQty{M: noeNAbs(q.M), D: q.D, U: q.U} }

func noeQMin(a, b noeQty) noeQty {
	if noeNCmp(a.M, b.M) <= 0 {
		return a
	}
	return b
}

func noeQMax(a, b noeQty) noeQty {
	if noeNCmp(a.M, b.M) >= 0 {
		return a
	}
	return b
}

var _ = noeRStr
var _ = noeCxEq
var _ = noeFailT[int]
var _ = noeDispX
`

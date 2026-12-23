package codegen

// runtimeSource is the fixed, stdlib-only runtime prelude appended to every
// generated program. Every helper name starts with "noe" (user identifiers that
// would collide are mangled), so the prelude can never be shadowed.
//
// Semantics notes (see package doc): Noether's Int is arbitrary precision; the
// generated code uses int64 with checked arithmetic that FAILS LOUDLY (exit 1,
// "error[E_...]" on stderr) instead of silently wrapping.
const runtimeSource = `
// ---- Noether runtime prelude (stdlib only; no cgo) ----

type noeUnit struct{}

type noeError struct{ code, msg string }

type noeFormatter interface{ noeFmt() string }

var noeOut = bufio.NewWriterSize(os.Stdout, 64*1024)

func noeFail(code, msg string) { panic(noeError{code, msg}) }

func noeMain0() (code int) {
	defer func() {
		if r := recover(); r != nil {
			noeOut.Flush()
			switch e := r.(type) {
			case noeError:
				os.Stderr.WriteString("error[" + e.code + "]: " + e.msg + "\n")
			case error:
				os.Stderr.WriteString("error[E_RUNTIME]: " + e.Error() + "\n")
			case string:
				os.Stderr.WriteString("error[E_RUNTIME]: " + e + "\n")
			default:
				os.Stderr.WriteString("error[E_RUNTIME]: unknown panic\n")
			}
			code = 1
		}
	}()
	noeMain()
	return 0
}

func main() {
	code := noeMain0()
	noeOut.Flush()
	os.Exit(code)
}

// ---- formatting (matches Noether's Display/Repr for the supported subset) ----

func noeFmtF(f float64) string { return strconv.FormatFloat(f, 'g', -1, 64) }

func noeRepr(v any) string {
	switch x := v.(type) {
	case int64:
		return strconv.FormatInt(x, 10)
	case float64:
		return noeFmtF(x)
	case bool:
		return strconv.FormatBool(x)
	case string:
		return strconv.Quote(x)
	case noeUnit:
		return "()"
	case noeFormatter:
		return x.noeFmt()
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() == reflect.Slice {
		parts := make([]string, rv.Len())
		for i := range parts {
			parts[i] = noeRepr(rv.Index(i).Interface())
		}
		return "[" + strings.Join(parts, ", ") + "]"
	}
	return "<unsupported>"
}

func noeDisp(v any) string {
	if s, ok := v.(string); ok {
		return s
	}
	return noeRepr(v)
}

func noePrint(nl bool, parts ...string) {
	for i, p := range parts {
		if i > 0 {
			noeOut.WriteByte(' ')
		}
		noeOut.WriteString(p)
	}
	if nl {
		noeOut.WriteByte('\n')
	}
}

// ---- assertions ----

func noeAssert(c bool, msg string) {
	if !c {
		noeFail("E_RUNTIME_ASSERT", msg)
	}
}

func noeAssertEq(a, b any, msg string) {
	if !reflect.DeepEqual(a, b) {
		noeFail("E_RUNTIME_ASSERT", "assert_eq failed: got "+noeRepr(a)+", want "+noeRepr(b)+msg)
	}
}

func noeEq(a, b any) bool { return reflect.DeepEqual(a, b) }

// ---- checked Int (int64 subset of Noether's arbitrary-precision Int) ----

const noeOverflow = "Int result does not fit in int64 (Noether Int is arbitrary precision; unsupported by Go codegen)"

func noeAddI(a, b int64) int64 {
	s := a + b
	if (a^s)&(b^s) < 0 {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return s
}

func noeSubI(a, b int64) int64 {
	s := a - b
	if (a^b)&(a^s) < 0 {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return s
}

func noeMulI(a, b int64) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	c := a * b
	if c/b != a || (a == -1 && b == math.MinInt64) || (b == -1 && a == math.MinInt64) {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return c
}

func noeNegI(a int64) int64 {
	if a == math.MinInt64 {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return -a
}

func noeAbsI(a int64) int64 {
	if a < 0 {
		return noeNegI(a)
	}
	return a
}

// noeDivI is exact Int division. Noether's Int/Int yields an exact Rat; when the
// quotient is not an integer the result is not representable here, so we fail.
func noeDivI(a, b int64) int64 {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	if a == math.MinInt64 && b == -1 {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	if a%b != 0 {
		noeFail("E_CODEGEN_RAT", "inexact Int/Int yields a Rat in Noether; unsupported by Go codegen (use idiv/floor_div)")
	}
	return a / b
}

func noeModI(a, b int64) int64 {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	if b == -1 {
		return 0
	}
	return a % b
}

func noeIdivI(a, b int64) int64 {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	if a == math.MinInt64 && b == -1 {
		noeFail("E_CODEGEN_INT_OVERFLOW", noeOverflow)
	}
	return a / b
}

func noeFloorDivI(a, b int64) int64 {
	q := noeIdivI(a, b)
	if (a%b != 0) && ((a < 0) != (b < 0)) {
		q--
	}
	return q
}

func noePowI(a, b int64) int64 {
	if b < 0 {
		noeFail("E_CODEGEN_RAT", "negative Int exponent yields a Rat in Noether; unsupported by Go codegen")
	}
	switch a {
	case 0:
		if b == 0 {
			return 1
		}
		return 0
	case 1:
		return 1
	case -1:
		if b%2 == 0 {
			return 1
		}
		return -1
	}
	r := int64(1)
	for i := int64(0); i < b; i++ {
		r = noeMulI(r, a)
	}
	return r
}

func noeGcd(a, b int64) int64 {
	a, b = noeAbsI(a), noeAbsI(b)
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// ---- Float ----

// noeF launders a float literal so Go never constant-folds Float arithmetic
// (typed constant folding is exact, IEEE runtime arithmetic is not).
func noeF(f float64) float64 { return f }

func noeDivF(a, b float64) float64 {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	return a / b
}

func noeModF(a, b float64) float64 {
	if b == 0 {
		noeFail("E_RUNTIME_DIV_ZERO", "division by zero")
	}
	return math.Mod(a, b)
}

func noeSqrtF(a float64) float64 {
	if a < 0 {
		noeFail("E_RUNTIME_DOMAIN", "sqrt of negative Float")
	}
	return math.Sqrt(a)
}

func noeMin[T int64 | float64 | string](a, b T) T {
	if a <= b {
		return a
	}
	return b
}

func noeMax[T int64 | float64 | string](a, b T) T {
	if a >= b {
		return a
	}
	return b
}

// ---- lists / strings ----

func noeIdx[T any](xs []T, i int64) T {
	if i < 0 || i >= int64(len(xs)) {
		noeFail("E_VC_REFUTED", "index out of bounds: 0 <= "+strconv.FormatInt(i, 10)+" && "+strconv.FormatInt(i, 10)+" < len(xs) with len(xs) = "+strconv.Itoa(len(xs)))
	}
	return xs[i]
}

func noePush[T any](xs []T, v T) []T {
	out := make([]T, len(xs)+1)
	copy(out, xs)
	out[len(xs)] = v
	return out
}

func noeRange(lo, hi int64) []int64 {
	if hi <= lo {
		return []int64{}
	}
	if hi-lo > 10_000_000 {
		noeFail("E_STEP_LIMIT", "range exceeds materialization limit")
	}
	out := make([]int64, 0, hi-lo)
	for i := lo; i < hi; i++ {
		out = append(out, i)
	}
	return out
}

func noeStrLen(s string) int64 { return int64(utf8.RuneCountInString(s)) }

var _ = noeStrLen
var _ = noeMin[int64]
var _ = noeMax[int64]
var _ = strings.Join
`

const runtimeImports = `import (
	"bufio"
	"math"
	"os"
	"reflect"
	"strconv"
	"strings"
	"unicode/utf8"
)
`

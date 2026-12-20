package eval

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/types"
	"noether/internal/value"
)

func evalSrc(t *testing.T, src string, opts Options) (*RunResult, string, error) {
	t.Helper()
	dir := t.TempDir()
	p := filepath.Join(dir, "test.noe")
	if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
		t.Fatalf("write temp: %v", err)
	}
	g, lbag := loader.Load(p)
	if lbag != nil && lbag.HasErrors() {
		t.Fatalf("load/parse error: %s", lbag.Render(g.Sources))
	}
	prog, _ := types.CheckProgram(g, types.Options{RuntimeContracts: opts.RuntimeContracts})
	var out strings.Builder
	ev := NewEvaluator(opts)
	ev.Stdout = func(s string) { out.WriteString(s) }
	if prog != nil {
		ev.Obligations = append(ev.Obligations, prog.Obligations...)
		ev.Graph = prog.Graph
	}
	var last value.Value = value.Unit()
	var err error
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		last, err = ev.ExecFile(mod.File, ev.Global, false)
		if err != nil {
			break
		}
	}
	return &RunResult{Value: last, Obligations: ev.Obligations, Meter: ev.Meter}, out.String(), err
}

func TestExactArithmeticAndUnits(t *testing.T) {
	src := `
assert(0.1 + 0.2 == 0.3)
assert((1 / 3) * 3 == 1)
assert_eq(idiv(-7, 2), -3)
assert_eq(floor_div(-7, 2), -4)
assert_eq(2^89 - 1, 618970019642690137449562111)
let d1 = 500 [m]
let d2 = 500 [m]
let dk = (d1 + d2) to [km]
assert_eq(dk, 1 [km])
println(dk)
`
	_, out, err := evalSrc(t, src, Options{})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if strings.TrimSpace(out) != "1 [km]" {
		t.Fatalf("got stdout %q, want %q", out, "1 [km]")
	}
}

func TestTailCallAndGuards(t *testing.T) {
	// Tail recursion well beyond MaxDepth=32 must succeed via trampoline
	tco := `
fn sum_tail(n: Int, acc: Int) -> Int {
    if n == 0 { acc } else { sum_tail(n - 1, acc + n) }
}
sum_tail(500, 0)
`
	res, _, err := evalSrc(t, tco, Options{MaxDepth: 32})
	if err != nil {
		t.Fatalf("TCO failed: %v", err)
	}
	if res.Value.String() != "125250" {
		t.Fatalf("got %s, want 125250", res.Value.String())
	}

	// Non-tail recursion beyond MaxDepth must fail with E_STACK_OVERFLOW
	nontail := `
fn fact(n: Int) -> Int {
    if n == 0 { 1 } else { n * fact(n - 1) }
}
fact(50)
`
	_, _, err = evalSrc(t, nontail, Options{MaxDepth: 10})
	var re *diag.RuntimeError
	if !errors.As(err, &re) || re.Diag.Code != "E_STACK_OVERFLOW" {
		t.Fatalf("expected E_STACK_OVERFLOW, got %v", err)
	}

	// Step limit must fail with E_STEP_LIMIT
	loop := `
let mut i = 0
while i < 10000 { i = i + 1 }
`
	_, _, err = evalSrc(t, loop, Options{MaxSteps: 50})
	if !errors.As(err, &re) || re.Diag.Code != "E_STEP_LIMIT" {
		t.Fatalf("expected E_STEP_LIMIT, got %v", err)
	}
}

func TestReturnInLoopAndClosures(t *testing.T) {
	src := `
fn find_first(xs: List[Int], target: Int) -> Int {
    let mut i = 0
    while i < len(xs) {
        if xs[i] == target {
            return i
        }
        i = i + 1
    }
    return -1
}
assert_eq(find_first([10, 20, 30, 40], 30), 2)
assert_eq(find_first([10, 20, 30, 40], 99), -1)

let nums = [1, 2, 3, 4, 5, 6]
let evens = filter(nums, |x| x % 2 == 0)
let doubled = map(evens, |x| x * 2)
let total = fold(doubled, 0, |acc, x| acc + x)
assert_eq(total, 24)
assert(sorted(doubled))
assert(!sorted([3, 1, 2]))
total
`
	res, _, err := evalSrc(t, src, Options{})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res.Value.String() != "24" {
		t.Fatalf("got %s, want 24", res.Value.String())
	}
}

func TestSoundnessRuntimeErrors(t *testing.T) {
	cases := []struct {
		name string
		src  string
		code string
	}{
		{"float_rat_mix", `let x = 1.5f + 1`, "E_PROMO_UNCERTIFIED"},
		{"interval_cmp", `if interval(0, 2) == interval(1, 3) { 1 } else { 0 }`, "E_INTERVAL_COERCE"},
		{"immutable_assign", `let x = 1; x = 2`, "E_IMMUTABLE"},
		{"div_zero", `let x = 1 / 0`, "E_RUNTIME_DIV_ZERO"},
		{"sin_dimensioned", `let y = sin(3.0 [m])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"dim_mismatch", `let z = 1 [m] + 2 [s]`, "E_DIM_MISMATCH"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, _, err := evalSrc(t, tc.src, Options{})
			var re *diag.RuntimeError
			if !errors.As(err, &re) || re.Diag.Code != tc.code {
				t.Fatalf("expected %s, got %v", tc.code, err)
			}
		})
	}
}

func TestReasonProveSolveAndCertify(t *testing.T) {
	src := `
sym a, b, q, qd, p_q
let p1 = prove ((a + b) * (a - b) == a^2 - b^2) by poly
assert_eq(p1.status, PROVED)
assert(verify_cert(p1.cert))

let s1 = solve sat {
    vars x, y;
    (x || y) && (!x || y) && (x || !y)
}
assert(s1.sat)
assert_eq(s1.status, PROVED)
assert(verify_cert(s1.cert))

let c1 = solve csp {
    var x in 1..4;
    var y in 1..4;
    x + y == 5 && x < y
}
assert(c1.sat)
assert_eq(c1.status, CHECKED)
assert(verify_cert(c1.cert))

let L = lagrangian(q, qd) { rat(1, 2) * qd^2 - rat(1, 2) * q^2 }
let H = hamiltonian(L)
assert(verify_cert(poly_eq(H, rat(1, 2) * p_q^2 + rat(1, 2) * q^2).cert))

let bchk = check (x * x >= 0) for x in -3..4
assert_eq(bchk.status, BOUNDED)
assert(verify_cert(bchk.cert))

let pi_r = buckingham_pi(#{ T: 1 [s], g: 1 [m/s^2], l: 1 [m] })
assert_eq(pi_r.status, PROVED)
assert(verify_cert(pi_r.cert))
`
	res, _, err := evalSrc(t, src, Options{})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if len(res.Obligations) == 0 {
		t.Fatal("expected emitted obligations")
	}
	for _, o := range res.Obligations {
		if err := kernel.VerifyObligation(&o); err != nil {
			t.Errorf("obligation %s (%s) failed kernel verify: %v", o.ID, o.Rule, err)
		}
	}
}

func TestRunTestsAndBench(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "suite.noe")
	src := `
test "exact math" {
    assert_eq(0.1 + 0.2, 0.3)
}
test "failing test" {
    assert(false, "boom")
}
bench "noop" {
    let x = 1 + 2
}
`
	if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	g, lbag := loader.Load(p)
	if lbag != nil && lbag.HasErrors() {
		t.Fatalf("load err: %v", lbag.Items)
	}
	prog := &types.TypedProgram{Graph: g}
	passed, failed, _ := RunTests(prog, Options{})
	if passed != 1 || failed != 1 {
		t.Fatalf("got passed=%d failed=%d, want 1, 1", passed, failed)
	}
	if err := RunBench(prog, Options{}, 3); err != nil {
		t.Fatalf("RunBench error: %v", err)
	}
}

func evalSrcNoCheck(t *testing.T, src string, opts Options) (*RunResult, string, error) {
	t.Helper()
	dir := t.TempDir()
	p := filepath.Join(dir, "test.noe")
	if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
		t.Fatalf("write temp: %v", err)
	}
	g, lbag := loader.Load(p)
	if lbag != nil && lbag.HasErrors() {
		t.Fatalf("load/parse error: %s", lbag.Render(g.Sources))
	}
	var out strings.Builder
	opts.Stdout = func(s string) { out.WriteString(s) }
	ev := NewEvaluator(opts)
	ev.Graph = g
	mod := g.Modules[g.Entry]
	last, err := ev.ExecFile(mod.File, ev.Global, false)
	return &RunResult{Value: last, Obligations: ev.Obligations, Meter: ev.Meter}, out.String(), err
}

func assertRuntimeCode(t *testing.T, err error, want string) {
	t.Helper()
	var re *diag.RuntimeError
	if !errors.As(err, &re) || re.Diag.Code != want {
		t.Fatalf("expected %s, got %v", want, err)
	}
}

func TestRangeOverflowAndMaxInt64(t *testing.T) {
	_, _, err := evalSrcNoCheck(t, `let xs = (-9223372036854775808)..9223372036854775807`, Options{})
	assertRuntimeCode(t, err, "E_STEP_LIMIT")

	_, _, err = evalSrcNoCheck(t, `let xs = range(-9223372036854775808, 9223372036854775807)`, Options{})
	assertRuntimeCode(t, err, "E_STEP_LIMIT")

	_, _, err = evalSrcNoCheck(t, `let xs = range(0, 99999999999999999999999)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")

	_, _, err = evalSrcNoCheck(t, `let xs = slice([1, 2, 3], 0, 99999999999999999999999)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")

	res, _, err := evalSrcNoCheck(t, `len(9223372036854775807..=9223372036854775807)`, Options{})
	if err != nil || res.Value.String() != "1" {
		t.Fatalf("MaxInt64..=MaxInt64: got (%v, %v), want (1, nil)", res.Value, err)
	}
	res, _, err = evalSrcNoCheck(t, `len(9223372036854775806..=9223372036854775807)`, Options{})
	if err != nil || res.Value.String() != "2" {
		t.Fatalf("MaxInt64-1..=MaxInt64: got (%v, %v), want (2, nil)", res.Value, err)
	}
}

func TestMemorySafetyCapsAndFloatModZero(t *testing.T) {
	_, _, err := evalSrcNoCheck(t, `
let mut s = "abcd"
let mut i = 0
while i < 30 {
    s = s + s
    i = i + 1
}
`, Options{MaxSteps: 10000})
	assertRuntimeCode(t, err, "E_STEP_LIMIT")

	_, _, err = evalSrcNoCheck(t, `
let mut x = 3
let mut i = 0
while i < 28 {
    x = x * x
    i = i + 1
}
`, Options{MaxSteps: 10000})
	assertRuntimeCode(t, err, "E_STEP_LIMIT")

	_, _, err = evalSrcNoCheck(t, `let x = 2^999999999`, Options{})
	assertRuntimeCode(t, err, "E_STEP_LIMIT")

	_, _, err = evalSrcNoCheck(t, `let x = 5.0f % 0.0f`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DIV_ZERO")
}

func TestTheoremRequiresAndShadowing(t *testing.T) {
	src := `
let x = 5
let y = 9
theorem eq_req(x: Int, y: Int) requires x == y { x == y } by auto
theorem pos_req(x: Int) requires x > 0 { x >= 0 } by auto
theorem ref_param(x: { v: Int | v > 0 }) { x >= 0 } by auto
`
	res, _, err := evalSrcNoCheck(t, src, Options{})
	if err != nil {
		t.Fatalf("unexpected theorem error: %v", err)
	}
	if len(res.Obligations) != 3 {
		t.Fatalf("expected 3 obligations, got %d", len(res.Obligations))
	}
	for _, o := range res.Obligations {
		if o.Status != kernel.StatusProved {
			t.Errorf("obligation %s: got status %s, want PROVED", o.ID, o.Status)
		}
		if verr := kernel.VerifyObligation(&o); verr != nil {
			t.Errorf("obligation %s failed kernel verify: %v", o.ID, verr)
		}
	}

	_, _, err = evalSrcNoCheck(t, `theorem bad_req(x: Int) requires x > 0 { x < 0 } by auto`, Options{})
	assertRuntimeCode(t, err, "E_VC_REFUTED")
}

func TestAll10TranscendentalBuiltins(t *testing.T) {
	src := `
assert(abs(asin(0.5f) - 0.5235987755982989f) < 1e-12f)
assert(abs(acos(0.5f) - 1.0471975511965979f) < 1e-12f)
assert(abs(atan(1.0f) - 0.7853981633974483f) < 1e-12f)
assert(abs(atan2(1.0f, 1.0f) - 0.7853981633974483f) < 1e-12f)
assert(abs(atan2(1.0f [m], 1.0f [m]) - 0.7853981633974483f) < 1e-12f)
let ia2m = atan2(1.0 [m], 1.0 [m])
assert(lo(ia2m) <= 0.7853981633974484f && hi(ia2m) >= 0.7853981633974482f)
assert(abs(sinh(0.0f)) < 1e-15f)
assert(abs(cosh(0.0f) - 1.0f) < 1e-15f)
assert(abs(tanh(0.0f)) < 1e-15f)
assert(abs(log(1.0f)) < 1e-15f)
assert(abs(log2(8.0f) - 3.0f) < 1e-15f)
assert(abs(log10(1000.0f) - 3.0f) < 1e-15f)

let ia = asin(0.5)
let ic = acos(0.5)
let it = atan(1)
let ia2 = atan2(1, 1)
let ia2n = atan2(-1, -1)
let ish = sinh(0)
let ich = cosh(0)
let ith = tanh(0)
let iln = log(1)
let il2 = log2(8)
let il10 = log10(1000)

assert(lo(ia) <= 0.5235987755982989f && hi(ia) >= 0.5235987755982988f)
assert(lo(ic) <= 1.0471975511965979f && hi(ic) >= 1.0471975511965976f)
assert(lo(it) <= 0.7853981633974484f && hi(it) >= 0.7853981633974482f)
assert(lo(ia2) <= 0.7853981633974484f && hi(ia2) >= 0.7853981633974482f)
assert(lo(ia2n) <= -2.3561944901923448f && hi(ia2n) >= -2.3561944901923453f)
assert(lo(ish) <= 0.0f && hi(ish) >= 0.0f)
assert(lo(ich) <= 1.0f && hi(ich) >= 1.0f)
assert(lo(ith) <= 0.0f && hi(ith) >= 0.0f)
assert(lo(iln) <= 0.0f && hi(iln) >= 0.0f)
assert(lo(il2) <= 3.0f && hi(il2) >= 3.0f)
assert(lo(il10) <= 3.0f && hi(il10) >= 3.0f)
`
	if _, _, err := evalSrcNoCheck(t, src, Options{}); err != nil {
		t.Fatalf("transcendentals failed: %v", err)
	}

	_, _, err := evalSrcNoCheck(t, `asin(2.0f)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")
	_, _, err = evalSrcNoCheck(t, `acos(-2.0f)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")
	_, _, err = evalSrcNoCheck(t, `log(0.0f)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")
	_, _, err = evalSrcNoCheck(t, `log2(-1.0f)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")
	_, _, err = evalSrcNoCheck(t, `log10(0.0f)`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")
	_, _, err = evalSrcNoCheck(t, `asin(0.5 [m])`, Options{})
	assertRuntimeCode(t, err, "E_DIM_NOT_DIMENSIONLESS")
	_, _, err = evalSrcNoCheck(t, `atan2(1.0 [m], 1.0 [s])`, Options{})
	assertRuntimeCode(t, err, "E_DIM_MISMATCH")
}

func TestArityCollatzPoissonCustomDimsAndBisectGoal(t *testing.T) {
	_, _, err := evalSrcNoCheck(t, `iv_pi(128, 256)`, Options{})
	assertRuntimeCode(t, err, "E_ARITY")
	_, _, err = evalSrcNoCheck(t, `iv_e(128, 256)`, Options{})
	assertRuntimeCode(t, err, "E_ARITY")
	_, _, err = evalSrcNoCheck(t, `prime_cert(7, 1, 2)`, Options{})
	assertRuntimeCode(t, err, "E_ARITY")

	res, _, err := evalSrcNoCheck(t, `collatz_sieve(4)`, Options{})
	if err != nil {
		t.Fatalf("collatz_sieve failed: %v", err)
	}
	rv := res.Value.(*value.RecordVal)
	rulesVal, _ := rv.Get("rules")
	rules := rulesVal.(value.ListVal).Items
	if len(rules) == 0 {
		t.Fatal("expected non-empty collatz_sieve rules")
	}
	firstRule := rules[0].String()
	if !strings.Contains(firstRule, "= 2^4*t +") || !strings.Contains(firstRule, "(n >= 2)") || strings.Contains(firstRule, "/2^4") {
		t.Fatalf("unexpected collatz_sieve rule format: %q", firstRule)
	}

	_, _, err = evalSrcNoCheck(t, `
sym q: Qty[m]
sym p: Qty[s]
sym r: Qty[kg]
sym pr: Qty[m]
poisson(q, p, [q, r], [p, pr])
`, Options{})
	assertRuntimeCode(t, err, "E_DIM_MISMATCH")

	_, _, err = evalSrcNoCheck(t, `
sym q, p
poisson(q, p, [q, q], [p, p])
`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")

	_, _, err = evalSrcNoCheck(t, `
sym q, p
poisson(q, p, [q], [q])
`, Options{})
	assertRuntimeCode(t, err, "E_RUNTIME_DOMAIN")

	ev := NewEvaluator(Options{})
	customVec, derr := ev.Dims.DefineCustomBase("Currency")
	if derr != nil {
		t.Fatalf("DefineCustomBase: %v", derr)
	}
	if got := ev.formatKernelDimVec(customVec); got != "Currency" {
		t.Fatalf("formatKernelDimVec(Currency) = %q, want Currency", got)
	}

	res, _, err = evalSrcNoCheck(t, `
sym x
bisect_root(x^5 - x - 1, x, 1, 2, rat(1, 10000000000000000000))
`, Options{})
	if err != nil {
		t.Fatalf("bisect_root failed: %v", err)
	}
	if len(res.Obligations) == 0 {
		t.Fatal("expected bisect_root obligation")
	}
	goal := res.Obligations[0].Goal
	lb := strings.LastIndex(goal, "[")
	rb := strings.LastIndex(goal, "]")
	if lb < 0 || rb <= lb {
		t.Fatalf("unexpected bisect_root goal: %q", goal)
	}
	parts := strings.Split(goal[lb+1:rb], ", ")
	if len(parts) != 2 || parts[0] == parts[1] {
		t.Fatalf("bisect_root goal collapsed endpoints: %q", goal)
	}
}

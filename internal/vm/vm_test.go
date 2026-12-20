package vm_test

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/parser"
	"noether/internal/types"
	"noether/internal/value"
	"noether/internal/vm"
)

func parseAndType(t *testing.T, src string) *types.TypedProgram {
	t.Helper()
	f, bag := parser.Parse("test.noe", src)
	if bag != nil && bag.HasErrors() {
		t.Fatalf("parse errors: %v", bag.Items)
	}
	g := &loader.Graph{
		Order: []string{"test.noe"},
		Modules: map[string]*loader.Module{
			"test.noe": {Path: "test.noe", File: f},
		},
	}
	prog, tbag := types.CheckProgram(g, types.Options{})
	if tbag != nil && tbag.HasErrors() {
		// Still return prog when testing runtime errors? Fail if unexpected.
		t.Fatalf("type errors for:\n%s\nerrors: %v", src, tbag.Items)
	}
	return prog
}

func parseOnly(t *testing.T, src string) *types.TypedProgram {
	t.Helper()
	f, bag := parser.Parse("test.noe", src)
	if bag != nil && bag.HasErrors() {
		t.Fatalf("parse errors: %v", bag.Items)
	}
	g := &loader.Graph{
		Order: []string{"test.noe"},
		Modules: map[string]*loader.Module{
			"test.noe": {Path: "test.noe", File: f},
		},
	}
	return &types.TypedProgram{Graph: g}
}

func mustRun(t *testing.T, src string, opts vm.Options) *vm.RunResult {
	t.Helper()
	prog := parseOnly(t, src)
	res, err := vm.Run(prog, opts)
	if err != nil {
		t.Fatalf("VM run failed:\n%s\nerror: %v", src, err)
	}
	return res
}

func mustRunErrCode(t *testing.T, src string, opts vm.Options, wantCode string) *diag.RuntimeError {
	t.Helper()
	prog := parseOnly(t, src)
	_, err := vm.Run(prog, opts)
	if err == nil {
		t.Fatalf("expected error %s, got nil for:\n%s", wantCode, src)
	}
	re, ok := err.(*diag.RuntimeError)
	if !ok {
		t.Fatalf("expected *diag.RuntimeError(%s), got %T: %v", wantCode, err, err)
	}
	if re.Diag.Code != wantCode {
		t.Fatalf("expected error code %s, got %s: %s", wantCode, re.Diag.Code, re.Diag.Message)
	}
	return re
}

func TestArithmeticAndUnitsAndPromotions(t *testing.T) {
	// Exact Int, Rat, Float, string concat
	res := mustRun(t, `let a = 1 + 2 * 3; let b = 1 / 3 + 1 / 6; (a, b, 2.5f + 1.5f, "no" + "ether")`, vm.Options{})
	got := value.FormatRepr(res.Value)
	if got != `(7, 1/2, 4, "noether")` {
		t.Fatalf("unexpected result: %s", got)
	}

	// Pre-resolved QtyLit & UnitConvExpr
	res = mustRun(t, `let d = 2 [km] + 500 [m]; d to [m]`, vm.Options{})
	if s := res.Value.String(); s != "2500 [m]" {
		t.Fatalf("expected 2500 [m], got %s", s)
	}

	// Uncertified Float + Int promotion rejected
	mustRunErrCode(t, `1 + 2.0f`, vm.Options{}, "E_PROMO_UNCERTIFIED")
	mustRunErrCode(t, `1 == 1.0f`, vm.Options{}, "E_PROMO_UNCERTIFIED")
	mustRunErrCode(t, `1 < 2.0f`, vm.Options{}, "E_PROMO_UNCERTIFIED")

	// Interval cannot silently coerce to Bool or mix with Float
	mustRunErrCode(t, `let iv = interval(1, 2); iv < 3`, vm.Options{}, "E_INTERVAL_COERCE")
	mustRunErrCode(t, `let iv = interval(1, 2); iv + 1.0f`, vm.Options{}, "E_PROMO_UNCERTIFIED")
	mustRunErrCode(t, `let iv = interval(1, 2); if iv { 1 } else { 2 }`, vm.Options{}, "E_INTERVAL_COERCE")

	// Dimension mismatch carries DimDiff
	re := mustRunErrCode(t, `1 [m] + 2 [s]`, vm.Options{}, "E_DIM_MISMATCH")
	if len(re.Diag.DimDiff) == 0 {
		t.Fatalf("expected non-empty DimDiff on E_DIM_MISMATCH, got %+v", re.Diag)
	}
}

func TestClosuresUpvaluesAndImmutability(t *testing.T) {
	// Nested closures with shared mutable upvalue
	src := `
fn make_counter(start: Int) {
	let mut n = start;
	|| {
		n = n + 1;
		n
	}
}
let c = make_counter(10);
(c(), c(), c())
`
	res := mustRun(t, src, vm.Options{})
	if got := res.Value.String(); got != "(11, 12, 13)" {
		t.Fatalf("expected (11, 12, 13), got %s", got)
	}

	// Per-iteration closure capture closes upvalues cleanly on loop scope exit
	src = `
let mut fns = [];
for i in 0..4 {
	let v = i * 10;
	fns = push(fns, || v);
}
[fns[0](), fns[1](), fns[2](), fns[3]()]
`
	res = mustRun(t, src, vm.Options{})
	if got := res.Value.String(); got != "[0, 10, 20, 30]" {
		t.Fatalf("expected [0, 10, 20, 30], got %s", got)
	}

	// E_IMMUTABLE on local, upvalue, and global
	mustRunErrCode(t, `fn f() { let x = 1; x = 2; } f()`, vm.Options{}, "E_IMMUTABLE")
	mustRunErrCode(t, `fn f() { let x = 1; let g = || { x = 2; }; g() } f()`, vm.Options{}, "E_IMMUTABLE")
	mustRunErrCode(t, `let x = 1; x = 2;`, vm.Options{}, "E_IMMUTABLE")
	mustRunErrCode(t, `const C = 1; C = 2;`, vm.Options{}, "E_IMMUTABLE")
}

func TestTailCallTrampoline(t *testing.T) {
	src := `
fn sum_tail(n: Int, acc: Int) -> Int {
	if n == 0 {
		acc
	} else {
		sum_tail(n - 1, acc + n)
	}
}
sum_tail(100000, 0)
`
	res := mustRun(t, src, vm.Options{MaxDepth: 32, MaxSteps: 10_000_000})
	if got := res.Value.String(); got != "5000050000" {
		t.Fatalf("expected 5000050000, got %s", got)
	}
	if res.Meter.Steps == 0 || res.Meter.Ops["+"] == 0 {
		t.Fatalf("expected non-zero meter steps/ops, got steps=%d ops=%v", res.Meter.Steps, res.Meter.Ops)
	}
}

func TestLazyRangesAndLoops(t *testing.T) {
	src := `
let mut s = 0;
for i in 0..50000 {
	if i == 100000 {
		break;
	}
	s = s + i;
}
s
`
	res := mustRun(t, src, vm.Options{})
	if got := res.Value.String(); got != "1249975000" {
		t.Fatalf("expected 1249975000, got %s", got)
	}

	// Inclusive range with continue & break
	src = `
let mut s = 0;
for i in 1..=10 {
	if i % 2 == 0 {
		continue;
	}
	if i > 7 {
		break;
	}
	s = s + i;
}
s
`
	res = mustRun(t, src, vm.Options{})
	if got := res.Value.String(); got != "16" {
		t.Fatalf("expected 16, got %s", got)
	}
}

func TestMatchADTsRecordsMaps(t *testing.T) {
	src := `
type Expr = Num(Int) | Pair { a: Int, b: Int } | Zero;
fn eval_e(e: Expr) -> Int {
	match e {
		Zero => 0,
		Num(x) if x > 10 => x * 2,
		Num(x) => x,
		Pair { a, b } => a + b,
	}
}
let m = #{ name: "noether", ver: 2 };
let xs = [1, 2, 3, 4];
let tail_len = match xs {
	[h, ..rest] => h * 100 + len(rest),
	_ => -1,
};
let or_res = match 2 {
	1 | 2 | 3 => true,
	_ => false,
};
(eval_e(Zero), eval_e(Num(5)), eval_e(Num(12)), eval_e(Pair { a: 3, b: 4 }), m.name, m["ver"], tail_len, or_res)
`
	res := mustRun(t, src, vm.Options{})
	if got := value.FormatRepr(res.Value); got != `(0, 5, 24, 7, "noether", 2, 103, true)` {
		t.Fatalf("unexpected match result: %s", got)
	}

	mustRunErrCode(t, `match 42 { 1 => "one", 2 => "two" }`, vm.Options{}, "E_MATCH_NONEXHAUSTIVE")
}

func TestI64OverflowFallback(t *testing.T) {
	maxI64 := fmt.Sprintf("%d", int64(math.MaxInt64))
	minI64 := fmt.Sprintf("%d", int64(math.MinInt64))

	res := mustRun(t, fmt.Sprintf(`(%s + 1, %s - 1, %s * 2, -(%s))`, maxI64, minI64, maxI64, minI64), vm.Options{})
	want := "(9223372036854775808, -9223372036854775809, 18446744073709551614, 9223372036854775808)"
	if got := res.Value.String(); got != want {
		t.Fatalf("overflow fallback mismatch:\n got: %s\nwant: %s", got, want)
	}

	// OpLoopIncI64 overflow promotion
	src := fmt.Sprintf(`
fn f() {
	let mut x = %s;
	x = x + 5;
	x = x + 5;
	x
}
f()
`, maxI64)
	res = mustRun(t, src, vm.Options{})
	if got := res.Value.String(); got != "9223372036854775817" {
		t.Fatalf("OpLoopIncI64 overflow mismatch: got %s", got)
	}
}

func TestLimitsAndMemoryCaps(t *testing.T) {
	mustRunErrCode(t, `let mut i = 0; while true { i = i + 1; }`, vm.Options{MaxSteps: 500}, "E_STEP_LIMIT")
	mustRunErrCode(t, `fn boom(n: Int) -> Int { 1 + boom(n + 1) } boom(0)`, vm.Options{MaxDepth: 32}, "E_STACK_OVERFLOW")
	mustRunErrCode(t, `[1, 2, 3, 4, 5, 6, 7, 8]`, vm.Options{MaxAllocBytes: 64}, "E_OOM")
	mustRunErrCode(t, `2 ^ 2000000`, vm.Options{}, "E_STEP_LIMIT")
}

func TestDomainCallbacksAndDisassemble(t *testing.T) {
	prog := parseOnly(t, `let x = 7; ext_double(x)`)
	cprog, err := vm.Compile(prog, vm.Options{})
	if err != nil {
		t.Fatalf("compile failed: %v", err)
	}
	dis := cprog.Main.Disassemble()
	if !strings.Contains(dis, "GET_GLOBAL") || !strings.Contains(dis, "CALL") {
		t.Fatalf("unexpected disassembly:\n%s", dis)
	}

	res, err := vm.Run(prog, vm.Options{
		DomainCall: func(name string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error) {
			if name == "ext_double" && len(args) == 1 {
				iv := args[0].(value.IntVal)
				return value.Int(iv.V.Add(iv.V)), true, nil
			}
			return nil, false, nil
		},
	})
	if err != nil {
		t.Fatalf("DomainCall failed: %v", err)
	}
	if res.Value.String() != "14" {
		t.Fatalf("expected 14, got %s", res.Value.String())
	}

	// DomainNode test (OpReason)
	prog = parseOnly(t, `let k = 42; prove k == 42`)
	res, err = vm.Run(prog, vm.Options{
		DomainNode: func(kind string, node ast.Node, env *value.Env, ctx *value.CallContext, rec func(kernel.Obligation)) (value.Value, bool, error) {
			if kind != "reason" {
				return nil, false, nil
			}
			kv, ok := env.Lookup("k")
			if !ok || kv.String() != "42" {
				return nil, true, fmt.Errorf("expected k=42 in materialized env, got %v (ok=%v)", kv, ok)
			}
			rec(kernel.Obligation{ID: "t1", Rule: "test", Status: kernel.StatusProved})
			return value.Status(kernel.StatusProved), true, nil
		},
	})
	if err != nil {
		t.Fatalf("DomainNode failed: %v", err)
	}
	if res.Value.String() != "PROVED" || len(res.Obligations) != 1 {
		t.Fatalf("unexpected DomainNode result: val=%s obs=%d", res.Value, len(res.Obligations))
	}
}

func TestHigherOrderBuiltinsAndTypedCheck(t *testing.T) {
	src := `
let xs = [1, 2, 3, 4, 5];
let ys = map(filter(xs, |x: Int| x > 2), |x: Int| x * x);
fold(ys, 0, |acc: Int, x: Int| acc + x)
`
	prog := parseAndType(t, src)
	res, err := vm.Run(prog, vm.Options{})
	if err != nil {
		t.Fatalf("VM run failed: %v", err)
	}
	if res.Value.String() != "50" {
		t.Fatalf("expected 50, got %s", res.Value.String())
	}
}

func TestRuntimeContracts(t *testing.T) {
	src := `
fn inc_pos(x: Int) -> Int
	requires x > 0
	ensures result > x
{
	x + 1
}
inc_pos(5)
`
	res := mustRun(t, src, vm.Options{RuntimeContracts: true})
	if res.Value.String() != "6" {
		t.Fatalf("expected 6, got %s", res.Value.String())
	}
	mustRunErrCode(t, `
fn inc_pos(x: Int) -> Int
	requires x > 0
	ensures result > x
{
	x + 1
}
inc_pos(0)
`, vm.Options{RuntimeContracts: true}, "E_RUNTIME_ASSERT")
	mustRunErrCode(t, `
fn bad_post(x: Int) -> Int
	requires x > 0
	ensures result > x
{
	x - 1
}
bad_post(5)
`, vm.Options{RuntimeContracts: true}, "E_RUNTIME_ASSERT")
	mustRunErrCode(t, `
fn bad_inv() -> Int {
	let mut i = 0;
	while i < 3 invariant i < 2 {
		i = i + 1;
	}
	i
}
bad_inv()
`, vm.Options{RuntimeContracts: true}, "E_RUNTIME_ASSERT")
}

func BenchmarkVMTightWhileLoop(b *testing.B) {
	src := `
fn loop_sum(n: Int) -> Int {
	let mut i = 0;
	let mut s = 0;
	while i < n {
		s = s + i;
		i = i + 1;
	}
	s
}
loop_sum(50000)
`
	f, _ := parser.Parse("bench.noe", src)
	prog := &types.TypedProgram{
		Graph: &loader.Graph{
			Order:   []string{"bench.noe"},
			Modules: map[string]*loader.Module{"bench.noe": {Path: "bench.noe", File: f}},
		},
	}
	cprog, err := vm.Compile(prog, vm.Options{})
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		v := vm.NewVM(vm.Options{})
		if _, err := v.ExecProgram(cprog); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkVMLazyRangeLoop(b *testing.B) {
	src := `
fn range_sum(n: Int) -> Int {
	let mut s = 0;
	for i in 0..n {
		s = s + i;
	}
	s
}
range_sum(50000)
`
	f, _ := parser.Parse("bench.noe", src)
	prog := &types.TypedProgram{
		Graph: &loader.Graph{
			Order:   []string{"bench.noe"},
			Modules: map[string]*loader.Module{"bench.noe": {Path: "bench.noe", File: f}},
		},
	}
	cprog, err := vm.Compile(prog, vm.Options{})
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		v := vm.NewVM(vm.Options{})
		if _, err := v.ExecProgram(cprog); err != nil {
			b.Fatal(err)
		}
	}
}

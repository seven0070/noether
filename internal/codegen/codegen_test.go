package codegen

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// runGen emits Go for src, builds a native binary, runs it and returns stdout, stderr and exit code.
func runGen(t *testing.T, src string) (string, string, int) {
	t.Helper()
	res, err := EmitGoSource("case.noe", src)
	if err != nil {
		t.Fatalf("EmitGoSource: %v\n--- source ---\n%s", err, src)
	}
	return runGo(t, res.GoSource)
}

func runGo(t *testing.T, goSrc string) (string, string, int) {
	t.Helper()
	bin := filepath.Join(t.TempDir(), "prog")
	if err := BuildGoBinary(goSrc, bin); err != nil {
		t.Fatalf("BuildGoBinary: %v\n%s", err, goSrc)
	}
	cmd := exec.Command(bin)
	var so, se bytes.Buffer
	cmd.Stdout, cmd.Stderr = &so, &se
	err := cmd.Run()
	code := 0
	if ee, ok := err.(*exec.ExitError); ok {
		code = ee.ExitCode()
	} else if err != nil {
		t.Fatalf("run: %v", err)
	}
	return so.String(), se.String(), code
}

func repoRoot(t *testing.T) string {
	_, f, _, _ := runtime.Caller(0)
	return filepath.Join(filepath.Dir(f), "..", "..")
}

// interp runs bin/noether (the reference interpreter) when it is available.
func interp(t *testing.T, src string) (string, bool) {
	bin := filepath.Join(repoRoot(t), "bin", "noether")
	if _, err := os.Stat(bin); err != nil {
		return "", false
	}
	p := filepath.Join(t.TempDir(), "ref.noe")
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(bin, "run", p)
	cmd.Env = append(os.Environ(), "NOETHER_LEDGER=off")
	var so bytes.Buffer
	cmd.Stdout = &so
	if err := cmd.Run(); err != nil {
		t.Fatalf("reference interpreter failed on case: %v", err)
	}
	return so.String(), true
}

type progCase struct {
	name string
	src  string
	want string
}

var progCases = []progCase{
	{"hello", "let msg = \"Hello, World!\"\nprintln(msg)\n", "Hello, World!\n"},
	{"fib_recursion", "fn fib(n: Int) -> Int {\n  if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }\n}\nassert_eq(fib(10), 55)\nprintln(fib(10))\n", "55\n"},
	{"multi_fn_mutual_recursion", `fn is_even(n: Int) -> Bool { if n == 0 { true } else { is_odd(n - 1) } }
fn is_odd(n: Int) -> Bool { if n == 0 { false } else { is_even(n - 1) } }
fn add3(a: Int, b: Int, c: Int) -> Int { a + b + c }
println(is_even(10), is_odd(7), is_even(3))
println(add3(1, 2, 3))
`, "true true false\n6\n"},
	{"while_break_continue", `let mut i = 0
let mut sum = 0
while true {
  i = i + 1
  if i > 10 { break }
  if i % 2 == 0 { continue }
  sum = sum + i
}
println(sum)
`, "25\n"},
	{"for_ranges_and_lists", `let mut acc = 0
for i in 0..5 { acc = acc + i }
println(acc)
for j in 1..=3 { print(j) }
println("")
for x in [10, 20, 30] { println(x) }
for k in range(2, 5) { print(k, "") }
println("")
`, "10\n123\n10\n20\n30\n2 3 4 \n"},
	{"if_else_chain_value", `fn grade(n: Int) -> String {
  if n >= 90 { "A" } else if n >= 80 { "B" } else if n >= 70 { "C" } else { "F" }
}
println(grade(95), grade(85), grade(75), grade(10))
let r = if 1 < 2 { 10 } else { 20 }
println(r)
`, "A B C F\n10\n"},
	{"early_return", `fn f(n: Int) -> Int {
  if n > 0 { return 1 }
  0
}
println(f(3), f(0))
`, "1 0\n"},
	{"strings", `let a = "foo"
let b = "bar"
println(a + b)
println(len("héllo"))
println(a == "foo", a != b, a < b)
println(str(42) + "!")
`, "foobar\n5\ntrue true false\n42!\n"},
	{"floats", `println(1.5f + 2.0f)
println(0.1f + 0.2f)
println(3.0f / 2.0f)
println(sqrt(4.0f), abs(-2.5f), min(1.0f, 2.0f), max(1.0f, 2.0f))
println(pow(2.0f, 3), pow(2.0f, 0.5f))
println(7.0f % 2.0f)
println(to_float(3) / 2.0f)
println(1e26f, 1.0e-7f, 123456789.125f, 100000.0f, 1000000.0f)
println(floor(2.7f), ceil(2.1f))
`, "3.5\n0.30000000000000004\n1.5\n2 2.5 1 2\n8 1.4142135623730951\n1\n1.5\n1e+26 1e-07 1.23456789125e+08 100000 1e+06\n2 3\n"},
	{"ints_builtins_ops", `println(abs(-3), min(2, 3), max(2, 3), pow(2, 10), 2 ^ 5)
println(10 % 3, -7 % 3, 6 / 2, -(3), 2 * -3)
println(idiv(7, 2), idiv(-7, 2), floor_div(-7, 2), gcd(12, 18))
`, "3 2 3 1024 32\n1 -1 3 -3 -6\n3 -3 -4 6\n"},
	{"bools", `println(true && false || true, !true, 1 != 2, 1.5f == 1.5f)
fn boom() -> Bool { println("side effect"); true }
println(false && boom())
println(true || boom())
`, "true false true true\nfalse\ntrue\n"},
	{"lists", `let xs = [1, 2, 3]
println(xs, len(xs), xs[1])
let ys = push(xs, 4)
println(ys, xs)
println([1.5f, 2.0f], ["a", "b"], [true], [[1], [2, 3]])
let empty: [Int] = []
println(empty, len(empty))
println(xs == [1, 2, 3], xs != ys)
fn total(v: [Int]) -> Int {
  let mut t = 0
  for e in v { t = t + e }
  t
}
println(total(ys))
`, "[1, 2, 3] 3 2\n[1, 2, 3, 4] [1, 2, 3]\n[1.5, 2] [\"a\", \"b\"] [true] [[1], [2, 3]]\n[] 0\ntrue true\n10\n"},
	{"records", `type P = { x: Int, y: Int }
fn norm1(p: P) -> Int { abs(p.x) + abs(p.y) }
let p = P { x: 3, y: -4 }
println(p)
println(p.x, norm1(p))
println(p == P { x: 3, y: -4 })
`, "P { x: 3, y: -4 }\n3 7\ntrue\n"},
	{"shadowing_and_scopes", `let y = 5
{ let y = 6
  println(y) }
println(y)
fn g() { println("g") }
g()
println(g())
`, "6\n5\ng\ng\n()\n"},
	{"match", `fn name(n: Int) -> String {
  match n {
    0 => "zero",
    1 | 2 => "small",
    k if k > 100 => "huge",
    _ => "other",
  }
}
println(name(0), name(2), name(500), name(50))
`, "zero small huge other\n"},
	{"globals_visible_in_fns", "const K = 7\nlet mut counter = 0\nfn twice() -> Int { K * 2 }\ncounter = counter + twice()\ncounter = counter + K\nprintln(counter)\n", "21\n"},
	{"keywords_as_names", `let type_ = 1
let func = 2
let len2 = func + type_
fn main() -> Int { len2 }
println(main())
`, "3\n"},
	{"advanced_control_flow_and_eval_order", `fn classify(n: Int) -> String {
  match n {
    0 => "zero",
    k if k < 0 => "neg",
    _ => { if n % 2 == 0 { "even" } else { "odd" } },
  }
}
fn collatz(n: Int) -> Int {
  let mut x = n
  let mut steps = 0
  while x != 1 {
    x = if x % 2 == 0 { idiv(x, 2) } else { 3 * x + 1 }
    steps = steps + 1
  }
  steps
}
fn first_neg(xs: [Int]) -> Int {
  for x in xs { if x < 0 { return x } }
  0
}
fn tick(label: String) -> Int { println(label); 1 }
println(classify(0), classify(-5), classify(4), classify(7))
println(collatz(27))
println(first_neg([3, -2, 5]), first_neg([1]))
println(tick("a") + tick("b") * tick("c"))
let mut i = 0
while (if i < 3 { true } else { false }) { i = i + 1 }
println(i)
let nested = if i > 2 { if i > 5 { "big" } else { "mid" } } else { "small" }
println(nested)
`, "zero neg even odd\n111\n-2 0\na\nb\nc\n2\n3\nmid\n"},
	{"theorem_skipped", `theorem t(a: Int, b: Int) { (a + b) * (a - b) == a^2 - b^2 }
println("ok")
`, "ok\n"},
}

func TestProgramsNativeMatchExpected(t *testing.T) {
	for _, c := range progCases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			so, se, code := runGen(t, c.src)
			if code != 0 || se != "" {
				t.Fatalf("exit=%d stderr=%q", code, se)
			}
			if so != c.want {
				t.Fatalf("stdout mismatch\n got: %q\nwant: %q", so, c.want)
			}
			// Differential check against the reference interpreter when bin/noether exists.
			if ref, ok := interp(t, c.src); ok && ref != so {
				t.Fatalf("diverges from interpreter\n compiled: %q\n interp:   %q", so, ref)
			}
		})
	}
}

func TestRuntimeErrorsExitOneWithStructuredStderr(t *testing.T) {
	cases := []struct{ name, src, wantStdout, wantErr string }{
		{"assert", "println(1)\nassert(1 == 2)\n", "1\n", "error[E_RUNTIME_ASSERT]"},
		{"assert_eq", "assert_eq(1, 2)\nprintln(\"after\")\n", "", "error[E_RUNTIME_ASSERT]"},
		{"index_oob", "fn at(xs: [Int], i: Int) -> Int { xs[i] }\nprintln(at([1,2,3], 5))\n", "", "error[E_VC_REFUTED]"},
		{"float_div_zero", "fn d(a: Float, b: Float) -> Float { a / b }\nprintln(d(1.0f, 0.0f))\n", "", "error[E_RUNTIME_DIV_ZERO]"},
		{"int_overflow_is_loud", "fn f(n: Int) -> Int { if n == 0 { 1 } else { 2 * f(n - 1) } }\nprintln(f(70))\n", "", "error[E_CODEGEN_INT_OVERFLOW]"},
		{"inexact_int_div_is_exact_rat_not_error", "println(1)\nprintln(7 / 2)\n", "", ""},
		{"negative_dynamic_int_pow_is_loud", "fn p(n: Int) -> Int { 2 ^ n }\nprintln(1)\nprintln(p(0 - 1))\n", "1\n", "error[E_CODEGEN_RAT]"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			so, se, code := runGen(t, c.src)
			if c.wantErr == "" { // Int/Int is exact Rat now: succeeds with the interpreter's output
				if code != 0 || se != "" || so != "1\n7/2\n" {
					t.Fatalf("exit=%d stdout=%q stderr=%q", code, so, se)
				}
				return
			}
			if code != 1 || !strings.HasPrefix(se, c.wantErr) || so != c.wantStdout {
				t.Fatalf("exit=%d stdout=%q stderr=%q (want exit 1, stdout %q, stderr prefix %q)", code, so, se, c.wantStdout, c.wantErr)
			}
		})
	}
}

func TestUnsupportedConstructsAreRejectedNotMiscompiled(t *testing.T) {
	cases := map[string]string{
		"empty_list":    "let e = []\nprintln(e)\n",
		"sqrt_int":      "println(sqrt(2))\n",
		"unknown_call":  "println(sum([1]))\n",
		"generic_adt":   "type Box[T] = Box(T)\nprintln(1)\n",
		"steps_meter":   "println(steps())\n",
		"steps_raw_use": "fn f(n: Int) -> Int {\n  let s0 = steps()\n  s0 + n\n}\nprintln(f(1))\n",
		"steps_closure": "fn f(n: Int) -> Int {\n  let s0 = steps()\n  let g = |x: Int| x + 1\n  let s1 = steps()\n  g(n) + (s1 - s0)\n}\nprintln(f(1))\n",
	}
	for name, src := range cases {
		if _, err := EmitGoSource(name+".noe", src); err == nil {
			t.Errorf("%s: expected an error, got success", name)
		}
	}
}

func TestEmitGoFileAndStamping(t *testing.T) {
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "s.noe")
	src := "theorem sq(a: Int, b: Int) { (a + b) * (a - b) == a^2 - b^2 }\nfn f(n: Int) -> Int { n + 1 }\nprintln(f(1))\n"
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	res, err := EmitGo(srcPath)
	if err != nil {
		t.Fatal(err)
	}
	if res.CodegenStatus != "CHECKED" || res.SourceStatus != "CHECKED" {
		t.Fatalf("status must be CHECKED, got source=%s codegen=%s", res.SourceStatus, res.CodegenStatus)
	}
	if strings.Contains(res.GoSource, "PROVED") && !strings.Contains(res.GoSource, "never PROVED") {
		t.Fatal("generated source must never claim PROVED")
	}
	for _, want := range []string{"Epistemic status: CHECKED", "// theorem sq: verified by the Noether kernel", "DO NOT EDIT"} {
		if !strings.Contains(res.GoSource, want) {
			t.Errorf("generated source missing %q", want)
		}
	}
	if len(res.Theorems) != 1 || res.Theorems[0] != "sq" || len(res.Functions) != 1 {
		t.Fatalf("theorems=%v functions=%v", res.Theorems, res.Functions)
	}
	if len(res.SourceSHA256) != 64 || len(res.GoSHA256) != 64 {
		t.Fatalf("bad digests: %q %q", res.SourceSHA256, res.GoSHA256)
	}
	// Determinism: same source -> byte-identical Go.
	res2, _ := EmitGo(srcPath)
	if res2.GoSHA256 != res.GoSHA256 {
		t.Fatal("codegen is not deterministic")
	}
	// The emitted program must not need anything beyond the standard library.
	for _, bad := range []string{"\"noether/", "github.com/", "golang.org/"} {
		if strings.Contains(res.GoSource, bad) {
			t.Fatalf("generated source imports non-stdlib package %s", bad)
		}
	}
}

func TestWASMBuildRichProgram(t *testing.T) {
	src := `type P = { x: Int, y: Int }
fn fib(n: Int) -> Int { if n <= 1 { n } else { fib(n - 1) + fib(n - 2) } }
let p = P { x: fib(10), y: 2 }
let mut s = 0.0f
for i in 0..4 { s = s + to_float(i) * 0.5f }
println(p, s, [1, 2, 3], "wasm")
assert_eq(p.x, 55)
`
	res, err := EmitGoSource("rich.noe", src)
	if err != nil {
		t.Fatal(err)
	}
	out := filepath.Join(t.TempDir(), "rich.wasm")
	if err := BuildWASM(res.GoSource, out); err != nil {
		t.Fatalf("BuildWASM: %v", err)
	}
	b, err := os.ReadFile(out)
	if err != nil || len(b) < 8 || string(b[:4]) != "\x00asm" {
		t.Fatalf("not a wasm module (err=%v, len=%d)", err, len(b))
	}
	// Run it under node (if available) to check real behaviour.
	node, nerr := exec.LookPath("node")
	goroot, gerr := exec.Command("go", "env", "GOROOT").Output()
	if nerr != nil || gerr != nil {
		t.Skip("node or GOROOT unavailable; WASM compiled but was not executed")
	}
	execJS := filepath.Join(strings.TrimSpace(string(goroot)), "lib", "wasm", "go_js_wasm_exec")
	if _, err := os.Stat(execJS); err != nil {
		t.Skip("go_js_wasm_exec not found")
	}
	_ = node
	cmd := exec.Command(execJS, out)
	var so bytes.Buffer
	cmd.Stdout = &so
	if err := cmd.Run(); err != nil {
		t.Fatalf("running wasm under node: %v", err)
	}
	if want := "P { x: 55, y: 2 } 3 [1, 2, 3] wasm\n"; so.String() != want {
		t.Fatalf("wasm stdout = %q, want %q", so.String(), want)
	}
}

func TestBuildGoBinaryNeedsNoModules(t *testing.T) {
	res, err := EmitGoSource("x.noe", "println(1 + 1)\n")
	if err != nil {
		t.Fatal(err)
	}
	so, _, code := runGo(t, res.GoSource)
	if code != 0 || so != "2\n" {
		t.Fatalf("exit=%d out=%q", code, so)
	}
}

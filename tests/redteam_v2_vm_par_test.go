package tests

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"testing"
	"time"

	"noether/internal/diag"
	"noether/internal/eval"
	nfmt "noether/internal/fmt"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/par"
	"noether/internal/repl"
	"noether/internal/types"
	"noether/internal/value"
	"noether/internal/vm"
)

type diffExecResult struct {
	val     string
	stdout  string
	errCode string
	errMsg  string
	obls    int
	status  string
	digest  string
	compErr bool
}

func runInProcessPair(t *testing.T, src string, maxSteps int64, maxDepth int, maxAlloc int64, runtimeContracts bool) (treeRes, vmRes diffExecResult) {
	t.Helper()
	tmp := t.TempDir()
	path := filepath.Join(tmp, "case.noe")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatalf("write temp noe: %v", err)
	}
	g, lbag := loader.Load(path)
	if lbag != nil && lbag.HasErrors() {
		code := lbag.Items[0].Code
		msg := lbag.Items[0].Message
		r := diffExecResult{errCode: code, errMsg: msg, compErr: true}
		return r, r
	}
	prog, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: runtimeContracts})
	if tbag != nil && tbag.HasErrors() {
		code := tbag.Items[0].Code
		msg := tbag.Items[0].Message
		r := diffExecResult{errCode: code, errMsg: msg, compErr: true}
		return r, r
	}
	if maxSteps <= 0 {
		maxSteps = 5_000_000
	}
	if maxDepth <= 0 {
		maxDepth = eval.DefaultMaxCallDepth
	}
	srcHash := "redteam_diff_hash"

	// Tree-walker execution
	var treeBuf bytes.Buffer
	var treeMu sync.Mutex
	eopts := eval.Options{
		MaxSteps:         maxSteps,
		MaxDepth:         maxDepth,
		RuntimeContracts: runtimeContracts,
		Stdout: func(s string) {
			treeMu.Lock()
			treeBuf.WriteString(s)
			treeMu.Unlock()
		},
	}
	tr, terr := eval.Run(prog, eopts)
	treeRes.stdout = treeBuf.String()
	if tr != nil {
		treeRes.val = value.FormatRepr(tr.Value)
		treeRes.obls = len(tr.Obligations)
		if len(tr.Obligations) > 0 {
			cert := eval.FinalizeAutoCert(srcHash, tr.Obligations)
			treeRes.status = string(cert.OverallStatus)
			treeRes.digest = cert.KernelDigestSHA256
		}
	}
	if terr != nil {
		var re *diag.RuntimeError
		if errors.As(terr, &re) {
			treeRes.errCode = re.Diag.Code
			treeRes.errMsg = re.Diag.Message
		} else {
			treeRes.errCode = "ERR"
			treeRes.errMsg = terr.Error()
		}
	}

	// VM execution
	var vmBuf bytes.Buffer
	var vmMu sync.Mutex
	vmEopts := eval.Options{
		MaxSteps:         maxSteps,
		MaxDepth:         maxDepth,
		RuntimeContracts: runtimeContracts,
		Stdout: func(s string) {
			vmMu.Lock()
			vmBuf.WriteString(s)
			vmMu.Unlock()
		},
	}
	dc, dn, da := eval.NewVMDomainBridge(vmEopts)
	vr, verr := vm.Run(prog, vm.Options{
		MaxSteps:         maxSteps,
		MaxDepth:         maxDepth,
		MaxAllocBytes:    maxAlloc,
		RuntimeContracts: runtimeContracts,
		Stdout:           vmEopts.Stdout,
		DomainCall:       dc,
		DomainNode:       dn,
		DomainArith:      da,
	})
	vmRes.stdout = vmBuf.String()
	if vr != nil {
		vmRes.val = value.FormatRepr(vr.Value)
		vmRes.obls = len(vr.Obligations)
		if len(vr.Obligations) > 0 {
			cert := eval.FinalizeAutoCert(srcHash, vr.Obligations)
			vmRes.status = string(cert.OverallStatus)
			vmRes.digest = cert.KernelDigestSHA256
		}
	}
	if verr != nil {
		var re *diag.RuntimeError
		if errors.As(verr, &re) {
			vmRes.errCode = re.Diag.Code
			vmRes.errMsg = re.Diag.Message
		} else {
			vmRes.errCode = "ERR"
			vmRes.errMsg = verr.Error()
		}
	}
	return treeRes, vmRes
}

func assertDiffMatch(t *testing.T, name string, treeRes, vmRes diffExecResult) {
	t.Helper()
	if treeRes.errCode != vmRes.errCode {
		t.Errorf("[%s] errCode mismatch: tree=%q (%s) vm=%q (%s) | treeVal=%s vmVal=%s | treeOut=%q vmOut=%q",
			name, treeRes.errCode, treeRes.errMsg, vmRes.errCode, vmRes.errMsg,
			treeRes.val, vmRes.val, treeRes.stdout, vmRes.stdout)
		return
	}
	if treeRes.errCode != "" {
		return
	}
	if treeRes.stdout != vmRes.stdout {
		t.Errorf("[%s] stdout mismatch:\n  tree: %q\n  vm:   %q", name, treeRes.stdout, vmRes.stdout)
	}
	if treeRes.val != vmRes.val {
		t.Errorf("[%s] value mismatch: tree=%s vm=%s", name, treeRes.val, vmRes.val)
	}
	if treeRes.obls != vmRes.obls || treeRes.status != vmRes.status || treeRes.digest != vmRes.digest {
		t.Errorf("[%s] cert mismatch: tree=(obls=%d status=%s digest=%s) vm=(obls=%d status=%s digest=%s)",
			name, treeRes.obls, treeRes.status, treeRes.digest, vmRes.obls, vmRes.status, vmRes.digest)
	}
}

func loadAndCheck(t *testing.T, src string) (*types.TypedProgram, *diag.Bag) {
	t.Helper()
	tmp := t.TempDir()
	path := filepath.Join(tmp, "p.noe")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatalf("write: %v", err)
	}
	g, lbag := loader.Load(path)
	if lbag != nil && lbag.HasErrors() {
		return nil, lbag
	}
	prog, tbag := types.CheckProgram(g, types.Options{})
	return prog, tbag
}

func TestRedTeamV2VMPar(t *testing.T) {
	t.Run("VMDiffClosuresAndUpvalues", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				"counter_factory_shared_upval",
				`module t
fn make_pair(start: Int) -> (fn() -> Int, fn() -> Int) {
  let mut c = start
  let inc = || { c = c + 1; c }
  let get = || c
  (inc, get)
}
let p1 = make_pair(10)
let p2 = make_pair(100)
let a = (p1.0)()
let b = (p1.0)()
let c = (p2.0)()
println(a, b, (p1.1)(), c, (p2.1)())
(a, b, c)`,
			},
			{
				"nested_3level_mut_upval",
				`module t
fn outer(x: Int) -> Int {
  let mut a = x
  fn mid(y: Int) -> fn(Int) -> Int {
    let mut b = y
    fn inner(z: Int) -> Int {
      a = a + z
      b = b + a
      b
    }
    inner
  }
  let f = mid(1)
  let r1 = f(2)
  let r2 = f(3)
  a * 100 + r1 * 10 + r2
}
outer(5)`,
			},
			{
				"closures_in_for_loop",
				`module t
let mut fns: List[fn() -> Int] = []
for i in 0..5 {
  fns = push(fns, || i * 10)
}
let mut acc = 0
for f in fns {
  acc = acc + f()
}
acc`,
			},
			{
				"closures_in_while_loop_shared_mut",
				`module t
let mut shared = 0
let mut fns: List[fn() -> Int] = []
let mut i = 0
while i < 4 {
  let snap = i
  fns = push(fns, || { shared = shared + 1; snap + shared })
  i = i + 1
}
let r = map(fns, |f: fn() -> Int| f())
println(r, shared)
r`,
			},
			{
				"shadowed_upvalues",
				`module t
let x = 1
fn test_shadow() -> Int {
  let f1 = || x
  let x = 2
  let f2 = || {
    let f3 = || x
    let x = 3
    f3() * 10 + x
  }
  f1() * 100 + f2()
}
test_shadow()`,
			},
			{
				"local_recursive_closure",
				`module t
fn run() -> Int {
  let k = 3
  fn fact_add(n: Int) -> Int {
    if n <= 1 { return k }
    n * fact_add(n - 1)
  }
  fact_add(5)
}
run()`,
			},
			{
				"mutual_recursion_globals",
				`module t
fn is_even(n: Int) -> Bool {
  if n == 0 { return true }
  is_odd(n - 1)
}
fn is_odd(n: Int) -> Bool {
  if n == 0 { return false }
  is_even(n - 1)
}
(is_even(10), is_odd(10), is_even(7), is_odd(7))`,
			},
			{
				"closure_captures_loop_var_with_continue_break",
				`module t
let mut fns: List[fn() -> Int] = []
for i in 0..6 {
  let v = i * i
  if i == 2 { continue }
  fns = push(fns, || v)
  if i == 4 { break }
}
map(fns, |f: fn() -> Int| f())`,
			},
		}
		for _, tc := range cases {
			tr, vr := runInProcessPair(t, tc.src, 0, 0, 0, false)
			assertDiffMatch(t, tc.name, tr, vr)
		}
	})

	t.Run("VMDiffControlFlowAndMatch", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				"nested_loops_break_continue",
				`module t
let mut sum = 0
for i in 0..5 {
  if i == 1 { continue }
  let mut j = 0
  while j < 5 {
    j = j + 1
    if j == 2 { continue }
    if j == 4 { break }
    sum = sum + i * 10 + j
  }
  if i == 3 { break }
}
sum`,
			},
			{
				"early_return_deep_nested",
				`module t
fn deep(x: Int) -> Int {
  for i in 0..10 {
    while true {
      match i {
        v if v == x => {
          if v > 3 {
            return v * 100
          } else {
            return v + 10
          }
        }
        _ => break,
      }
    }
  }
  -1
}
(deep(2), deep(5), deep(99))`,
			},
			{
				"short_circuit_div_zero_guard",
				`module t
let a = false && (1 / 0 == 0)
let b = true || (1 / 0 == 0)
let c = false => (1 / 0 == 0)
let d = !(false && (1 / 0 == 0))
(a, b, c, d)`,
			},
			{
				"match_adt_guards_or_rest",
				`module t
type E = Num(Int) | Pair(Int, Int) | Empty
fn eval_e(e: E) -> Int {
  match e {
    Empty => 0,
    Num(x) if x < 0 => -x,
    Num(x) => x * 2,
    Pair(a, b) if a == b => a * 10,
    Pair(a, b) => a + b,
  }
}
fn list_pat(xs: List[Int]) -> Int {
  match xs {
    [] => 0,
    [x] => x,
    [1 | 2, y, ..rest] => y + len(rest),
    [h, ..t] => h * 10 + len(t),
  }
}
(eval_e(Empty), eval_e(Num(-7)), eval_e(Num(4)), eval_e(Pair(3, 3)), eval_e(Pair(2, 5)),
 list_pat([]), list_pat([9]), list_pat([2, 8, 7, 6]), list_pat([5, 4, 3]))`,
			},
		}
		for _, tc := range cases {
			tr, vr := runInProcessPair(t, tc.src, 0, 0, 0, false)
			assertDiffMatch(t, tc.name, tr, vr)
		}
	})

	t.Run("VMDiffTailCallAndStackDepth", func(t *testing.T) {
		tailSrc := `module t
fn sum_tail(n: Int, acc: Int) -> Int {
  if n == 0 { return acc }
  sum_tail(n - 1, acc + n)
}
sum_tail(50000, 0)`
		tr, vr := runInProcessPair(t, tailSrc, 10_000_000, 50, 0, false)
		assertDiffMatch(t, "tail_50000_depth_50", tr, vr)
		if tr.errCode != "" || vr.errCode != "" {
			t.Errorf("expected tail recursion (50000 calls, maxDepth=50) to succeed in both; tree=%s(%s) vm=%s(%s)",
				tr.errCode, tr.errMsg, vr.errCode, vr.errMsg)
		}

		// Tail call in expression position (no explicit return) with if/match
		tailMatchSrc := `module t
fn countdown(n: Int, acc: Int) -> Int {
  match n {
    0 => acc,
    _ => countdown(n - 1, acc + 1),
  }
}
countdown(50000, 0)`
		tr2, vr2 := runInProcessPair(t, tailMatchSrc, 10_000_000, 50, 0, false)
		assertDiffMatch(t, "tail_match_50000_depth_50", tr2, vr2)

		// Non-tail recursion at maxDepth=50 MUST hit E_STACK_OVERFLOW in both!
		nonTailSrc := `module t
fn sum_nontail(n: Int) -> Int {
  if n == 0 { return 0 }
  n + sum_nontail(n - 1)
}
sum_nontail(200)`
		tr3, vr3 := runInProcessPair(t, nonTailSrc, 10_000_000, 50, 0, false)
		assertDiffMatch(t, "nontail_200_depth_50", tr3, vr3)
		if tr3.errCode != "E_STACK_OVERFLOW" || vr3.errCode != "E_STACK_OVERFLOW" {
			t.Errorf("expected E_STACK_OVERFLOW for non-tail recursion at depth 50: tree=%q vm=%q", tr3.errCode, vr3.errCode)
		}

		// VM ExecTests frame-leak check when tests hit runtime errors (use dynamic zero so typecheck passes)
		testLeak3 := `module t
fn boom() -> Int {
  let d = 0
  let _ = assert(d != 0, "boom")
  0
}
test "f1" { let _ = boom(); true }
test "f2" { let _ = boom(); true }
test "ok" { true }`
		prog3, tbag3 := loadAndCheck(t, testLeak3)
		if tbag3 != nil && tbag3.HasErrors() {
			t.Fatalf("unexpected type error in testLeak3: %v", tbag3.Items)
		}
		v3 := vm.NewVM(vm.Options{MaxDepth: 2})
		cprog3, err := vm.Compile(prog3, vm.Options{})
		if err != nil {
			t.Fatalf("compile testLeak3: %v", err)
		}
		if _, err := v3.ExecProgram(cprog3); err != nil {
			t.Fatalf("exec testLeak3: %v", err)
		}
		p3, f3, err3 := v3.ExecTests(cprog3)
		if p3 != 1 || f3 != 2 {
			t.Errorf("REAL BUG: VM ExecTests leaked frames across errors (MaxDepth=2): passed=%d failed=%d err=%v", p3, f3, err3)
		}

		// OpTailCall skipping caller's ensures contract when tail-calling a different function!
		tailEnsuresSrc := `module t
fn helper(v: Int) -> Int { v * v - v }
fn checked(x: Int) -> Int
  ensures result * result > 0
{
  helper(x)
}
checked(1)`
		trE, vrE := runInProcessPair(t, tailEnsuresSrc, 100_000, 50, 0, true)
		if trE.errCode != vrE.errCode || vrE.errCode != "E_RUNTIME_ASSERT" {
			t.Errorf("REAL BUG: OpTailCall ensures mismatch (RuntimeContracts=true): tree=%q(%s val=%s) vm=%q(%s val=%s)",
				trE.errCode, trE.errMsg, trE.val, vrE.errCode, vrE.errMsg, vrE.val)
		}
	})

	t.Run("VMDiffArithOverflowAndRanges", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{"min_i64_minus_1", `module t; -9223372036854775808 - 1`},
			{"max_i64_plus_1", `module t; 9223372036854775807 + 1`},
			{"min_i64_mul_neg1", `module t; -9223372036854775808 * -1`},
			{"min_i64_div_neg1", `module t; -9223372036854775808 / -1`},
			{"min_i64_idiv_neg1", `module t; idiv(-9223372036854775808, -1)`},
			{"min_i64_mod_neg1", `module t; -9223372036854775808 % -1`},
			{"neg_min_i64", `module t; -(-9223372036854775808)`},
			{"signed_mod_neg", `module t; (-5 % 3, 5 % -3, -5 % -3)`},
			{"f64_overflow", `module t; 1.0e308f * 10.0f`},
			{"f64_mod_zero", `module t; 5.0f % 0.0f`},
			{"f64_div_zero", `module t; 5.0f / 0.0f`},
			{"range_desc", `module t; let mut c = 0; for i in 5..1 { c = c + 1 }; c`},
			{"range_empty", `module t; let mut c = 0; for i in 5..5 { c = c + 1 }; c`},
			{"range_incl_empty", `module t; let mut c = 0; for i in 5..=4 { c = c + 1 }; c`},
			{"range_max_incl_max", `module t; let mut c = 0; for i in 9223372036854775807..=9223372036854775807 { c = c + 1 }; c`},
			{"range_min_to_max_val", `module t; -9223372036854775808..9223372036854775807`},
			{"range_min_to_max_for_break", `module t; let mut c = 0; for i in -9223372036854775808..9223372036854775807 { c = c + 1; break }; c`},
			{"loop_inc_overflow_max", `module t; let mut x = 9223372036854775806; for i in 0..4 { x = x + 1 }; x`},
			{"loop_inc_overflow_min", `module t; let mut x = -9223372036854775807; for i in 0..4 { x = x - 1 }; x`},
		}
		for _, tc := range cases {
			tr, vr := runInProcessPair(t, tc.src, 0, 0, 0, false)
			assertDiffMatch(t, tc.name, tr, vr)
		}
		// Explicitly verify 5.0f % 0.0f errors in both
		tr, vr := runInProcessPair(t, `module t; 5.0f % 0.0f`, 0, 0, 0, false)
		if tr.errCode == "" || vr.errCode == "" {
			t.Errorf("5.0f %% 0.0f must error in both: tree=%q vm=%q", tr.errCode, vr.errCode)
		}
	})

	t.Run("VMDiffRandomFuzz", func(t *testing.T) {
		rng := rand.New(rand.NewSource(20261220))
		genIntExpr := func(self func(int) string, d int) string {
			if d <= 0 {
				vals := []string{"0", "1", "-1", "2", "3", "7", "-5", "13", "x", "y"}
				return vals[rng.Intn(len(vals))]
			}
			switch rng.Intn(7) {
			case 0:
				return fmt.Sprintf("(%s + %s)", self(d-1), self(d-1))
			case 1:
				return fmt.Sprintf("(%s - %s)", self(d-1), self(d-1))
			case 2:
				return fmt.Sprintf("(%s * %s)", self(d-1), self(d-1))
			case 3:
				return fmt.Sprintf("(%s %% (%s))", self(d-1), self(d-1))
			case 4:
				return fmt.Sprintf("(-(%s))", self(d-1))
			case 5:
				return fmt.Sprintf("(if %s < %s { %s } else { %s })", self(d-1), self(d-1), self(d-1), self(d-1))
			default:
				return fmt.Sprintf("((|a: Int| a + %s)(%s))", self(d-1), self(d-1))
			}
		}
		var rec func(int) string
		rec = func(d int) string { return genIntExpr(rec, d) }

		for i := 0; i < 120; i++ {
			x := rng.Intn(21) - 10
			y := rng.Intn(21) - 10
			var body string
			switch i % 4 {
			case 0:
				e := rec(3)
				body = fmt.Sprintf("module f\nlet x = %d\nlet y = %d\nlet r = %s\nprintln(r)\nr", x, y, e)
			case 1:
				// Loops + mutable closure capture
				body = fmt.Sprintf(`module f
let x = %d
let y = %d
let mut acc = x
for i in 0..%d {
  if i == %d { continue }
  acc = acc + i * y - (i %% 3)
  if acc > 50 { break }
}
let c = || acc + 1
c()`, x, y, rng.Intn(8), rng.Intn(5))
			case 2:
				// Match + tuple + list + short-circuit
				body = fmt.Sprintf(`module f
let x = %d
let y = %d
let t = (x, y)
let r = match t {
  (a, b) if a > b && b != 0 => a %% b,
  (a, b) if a == b || a == 0 => a + b,
  (a, b) => a * b,
}
println(r)
r`, x, y)
			case 3:
				// Exact rational ops + comparisons
				d1 := rng.Intn(7) + 1
				d2 := rng.Intn(7) + 1
				body = fmt.Sprintf(`module f
let q1 = rat(%d, %d)
let q2 = rat(%d, %d)
let s = q1 + q2 - q1 * q2
let cmp = s > rat(0, 1)
(s, cmp)`, x, d1, y, d2)
			}
			tr, vr := runInProcessPair(t, body, 100_000, 100, 0, false)
			assertDiffMatch(t, fmt.Sprintf("fuzz_%03d", i), tr, vr)
		}
	})

	t.Run("VMResourceBoundsAndMalformed", func(t *testing.T) {
		// MaxSteps on infinite while loop
		tr, vr := runInProcessPair(t, `module t; while true {}`, 5000, 50, 0, false)
		if vr.errCode != "E_STEP_LIMIT" {
			t.Errorf("VM infinite while expected E_STEP_LIMIT, got %q (%s)", vr.errCode, vr.errMsg)
		}
		assertDiffMatch(t, "inf_while_max_steps", tr, vr)

		// MaxSteps on infinite tail recursion
		tr, vr = runInProcessPair(t, `module t; fn loop() -> Int { loop() }; loop()`, 5000, 50, 0, false)
		if vr.errCode != "E_STEP_LIMIT" {
			t.Errorf("VM infinite tailrec expected E_STEP_LIMIT, got %q (%s)", vr.errCode, vr.errMsg)
		}
		assertDiffMatch(t, "inf_tailrec_max_steps", tr, vr)

		// MaxAllocBytes on huge list creation inside VM
		listSrc := `module t
let mut xs: List[Int] = []
for i in 0..500 {
  xs = push(xs, i)
}
len(xs)`
		_, vrAlloc := runInProcessPair(t, listSrc, 100_000, 50, 1024, false)
		// List literal allocation directly uses OpList which charges alloc
		listLitSrc := `module t; [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]`
		_, vrLitAlloc := runInProcessPair(t, listLitSrc, 100_000, 50, 64, false)
		if vrLitAlloc.errCode != "E_OOM" {
			t.Errorf("VM OpList with MaxAllocBytes=64 expected E_OOM, got %q (%s)", vrLitAlloc.errCode, vrLitAlloc.errMsg)
		}
		if vrAlloc.errCode != "E_OOM" {
			t.Logf("NOTE: push() builtin does not charge VM MaxAllocBytes (got errCode=%q, val=%s)", vrAlloc.errCode, vrAlloc.val)
		}

		// Huge string concat hits E_STEP_LIMIT (16 MiB cap) in both
		strBombSrc := `module t
let mut s = "aaaaaaaa"
for i in 0..25 {
  s = s + s
}
len(s)`
		trS, vrS := runInProcessPair(t, strBombSrc, 100_000, 50, 0, false)
		assertDiffMatch(t, "str_concat_bomb", trS, vrS)
		if vrS.errCode != "E_STEP_LIMIT" {
			t.Errorf("huge string concat expected E_STEP_LIMIT, got %q", vrS.errCode)
		}

		// Stray '}' / malformed input under CLI --engine=vm
		bin := buildNoetherBin(t)
		root := repoRoot(t)
		tmp := t.TempDir()
		for _, bad := range []struct {
			name string
			src  string
		}{
			{"stray_rbrace", "}"},
			{"double_rbrace", "fn f() { 1 }}}"},
			{"unclosed_paren", "let x = (1 + 2"},
			{"empty_file", ""},
			{"nul_byte", "let x = 1\x00let y = 2"},
		} {
			p := rtWriteFile(t, tmp, bad.name+".noe", []byte(bad.src))
			res := runRT(bin, root, 5*time.Second, nil, "run", "--engine=vm", p)
			if rtIsCrash(res) || res.timedOut {
				t.Errorf("malformed %s crashed/timed out under --engine=vm: exit=%d stderr=%s", bad.name, res.exitCode, res.stderr)
			}
			if bad.name != "empty_file" && res.exitCode == 0 {
				t.Errorf("malformed %s unexpectedly exited 0 under --engine=vm", bad.name)
			}
		}

		// Check OpGetGlobal undefined identifier accessed as a VALUE (not called) when DomainCall != nil
		// Bypass typecheck via loader+vm.Compile directly on TypedProgram without running CheckProgram.
		undefPath := rtWriteFile(t, tmp, "undef_val.noe", []byte("module t\nlet x = totally_undefined_var_xyz\nx\n"))
		ug, ubag := loader.Load(undefPath)
		if ubag == nil || !ubag.HasErrors() {
			uprog := &types.TypedProgram{Graph: ug}
			dc, dn, da := eval.NewVMDomainBridge(eval.Options{})
			uvr, uerr := vm.Run(uprog, vm.Options{DomainCall: dc, DomainNode: dn, DomainArith: da})
			if uerr == nil {
				t.Errorf("REAL BUG: VM OpGetGlobal with DomainCall!=nil returned %s (%s) instead of E_UNDEFINED for undefined variable!",
					value.FormatRepr(uvr.Value), uvr.Value.Kind())
			}
		}
	})

	t.Run("ParallelRedTeam", func(t *testing.T) {
		bin := buildNoetherBin(t)
		root := repoRoot(t)
		tmp := t.TempDir()

		// 1. E_PAR_MUTABLE_CAPTURE direct & indirect cases
		mutCases := []struct {
			name string
			src  string
		}{
			{
				"direct_write",
				`module t
let mut acc: Int = 0
let _ = par_map([1,2,3,4], |x: Int| { acc = acc + x; x }, 4)`,
			},
			{
				"direct_read",
				`module t
let mut acc: Int = 0
let _ = par_map([1,2,3,4], |x: Int| x + acc, 4)`,
			},
			{
				"via_global_helper",
				`module t
let mut g: Int = 0
fn bump(x: Int) -> Int { g = g + x; g }
let _ = par_map([1,2,3,4], |x: Int| bump(x), 4)`,
			},
			{
				"via_nested_local_closure",
				`module t
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = || { x = x + 1; x }
  par_map([1,2,3,4,5,6,7,8], |i: Int| inc() + i, 4)
}
run()`,
			},
			{
				"via_closure_in_list",
				`module t
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = || { x = x + 1; x }
  let fns = [inc]
  par_map([1,2,3,4,5,6,7,8], |i: Int| (fns[0])() + i, 4)
}
run()`,
			},
			{
				"via_returned_closure",
				`module t
fn make_inc() -> fn() -> Int {
  let mut x: Int = 0
  || { x = x + 1; x }
}
let inc = make_inc()
par_map([1,2,3,4,5,6,7,8], |i: Int| inc() + i, 4)`,
			},
		}
		for _, mc := range mutCases {
			p := rtWriteFile(t, tmp, "mut_"+mc.name+".noe", []byte(mc.src))
			cRes := runRT(bin, root, 10*time.Second, nil, "check", "--json", p)
			combinedCheck := cRes.stdout + "\n" + cRes.stderr
			hasStatic := cRes.exitCode != 0 && strings.Contains(combinedCheck, "E_PAR_MUTABLE_CAPTURE")
			if !hasStatic {
				// If static check missed it, check if runtime catches it in BOTH tree and vm!
				tr, vr := runInProcessPair(t, mc.src, 200_000, 50, 0, false)
				t.Errorf("E_PAR_MUTABLE_CAPTURE BYPASS [%s]: check exit=%d (no E_PAR_MUTABLE_CAPTURE); runtime tree=%q(%s) vm=%q(%s) treeVal=%s vmVal=%s",
					mc.name, cRes.exitCode, tr.errCode, tr.errMsg, vr.errCode, vr.errMsg, tr.val, vr.val)
			}
		}

		// 2. par_reduce deterministic tree order across workers=1,2,4,8
		// 2a. Associative non-commutative string concat & exact rational add
		for _, kind := range []struct {
			name string
			src  func(w int) string
		}{
			{
				"str_concat",
				func(w int) string {
					return fmt.Sprintf(`module t
let xs = ["a","b","c","d","e","f","g","h","i","j"]
par_reduce(xs, "", |a: String, b: String| a + b, %d)`, w)
				},
			},
			{
				"exact_rat_add",
				func(w int) string {
					return fmt.Sprintf(`module t
let xs = [rat(1,2),rat(1,3),rat(1,4),rat(1,5),rat(1,6),rat(1,7),rat(1,8),rat(1,9),rat(1,10),rat(1,11)]
par_reduce(xs, rat(0,1), |a: Rat, b: Rat| a + b, %d)`, w)
				},
			},
			{
				"non_assoc_tree_shape",
				func(w int) string {
					return fmt.Sprintf(`module t
let xs = ["0","1","2","3","4","5","6","7","8","9","10","11"]
par_reduce(xs, "INIT", |a: String, b: String| "(" + a + "," + b + ")", %d)`, w)
				},
			},
		} {
			var baseline string
			for _, w := range []int{1, 2, 4, 8} {
				tr, vr := runInProcessPair(t, kind.src(w), 500_000, 50, 0, false)
				assertDiffMatch(t, fmt.Sprintf("par_reduce_%s_w%d", kind.name, w), tr, vr)
				if w == 1 {
					baseline = vr.val
				} else if vr.val != baseline {
					t.Errorf("par_reduce_%s workers=%d != workers=1:\n  w=1: %s\n  w=%d: %s",
						kind.name, w, baseline, w, vr.val)
				}
			}
		}

		// 3. Lowest-index error wins across workers=1,2,4,8 repeated 10x
		for _, w := range []int{1, 2, 4, 8} {
			errMapSrc := fmt.Sprintf(`module t
let xs = [0,1,2,3,4,5,6,7,8,9,10,11]
par_map(xs, |i: Int| {
  if i == 2 { assert(false, "FAIL_IDX_2") }
  if i == 7 { assert(false, "FAIL_IDX_7") }
  i
}, %d)`, w)
			errRangeSrc := fmt.Sprintf(`module t
par_range(0, 12, |i: Int| {
  if i == 2 { assert(false, "FAIL_IDX_2") }
  if i == 7 { assert(false, "FAIL_IDX_7") }
  i
}, %d)`, w)
			errFilterSrc := fmt.Sprintf(`module t
let xs = [0,1,2,3,4,5,6,7,8,9,10,11]
par_filter(xs, |i: Int| {
  if i == 2 { assert(false, "FAIL_IDX_2") }
  if i == 7 { assert(false, "FAIL_IDX_7") }
  i %% 2 == 0
}, %d)`, w)
			for rep := 0; rep < 10; rep++ {
				for _, ec := range []struct {
					label string
					src   string
				}{
					{"par_map", errMapSrc},
					{"par_range", errRangeSrc},
					{"par_filter", errFilterSrc},
				} {
					tr, vr := runInProcessPair(t, ec.src, 500_000, 50, 0, false)
					if !strings.Contains(tr.errMsg, "FAIL_IDX_2") {
						t.Errorf("%s w=%d rep=%d tree did not return lowest-index err (FAIL_IDX_2): got %q (%s)",
							ec.label, w, rep, tr.errCode, tr.errMsg)
					}
					if !strings.Contains(vr.errMsg, "FAIL_IDX_2") {
						t.Errorf("%s w=%d rep=%d vm did not return lowest-index err (FAIL_IDX_2): got %q (%s)",
							ec.label, w, rep, vr.errCode, vr.errMsg)
					}
				}
			}
		}

		// 4. par_range overflow, negative/zero workers, empty input, nested par_map
		for _, edge := range []struct {
			name    string
			src     string
			wantErr bool
		}{
			{"par_range_min_max", `module t; par_range(-9223372036854775808, 9223372036854775807, |i: Int| i, 4)`, true},
			{"par_range_neg_workers", `module t; par_range(0, 4, |i: Int| i, -1)`, true},
			{"par_map_zero_workers", `module t; par_map([1,2,3,4], |x: Int| x * 2, 0)`, false},
			{"par_map_empty", `module t; par_map([], |x: Int| x, 4)`, false},
			{"par_filter_empty", `module t; par_filter([], |x: Int| true, 4)`, false},
			{"par_reduce_empty", `module t; par_reduce([], 42, |a: Int, b: Int| a + b, 4)`, false},
			{"par_range_empty", `module t; par_range(5, 5, |i: Int| i, 4)`, false},
			{"par_range_desc", `module t; par_range(5, 1, |i: Int| i, 4)`, false},
			{"nested_par_map", `module t; par_map([1,2,3,4], |r: Int| par_map([10,20,30,40], |c: Int| r * c, 2), 2)`, false},
		} {
			tr, vr := runInProcessPair(t, edge.src, 500_000, 50, 0, false)
			assertDiffMatch(t, edge.name, tr, vr)
			if edge.wantErr && (tr.errCode == "" || vr.errCode == "") {
				t.Errorf("%s expected error, got tree=%q vm=%q", edge.name, tr.errCode, vr.errCode)
			}
			if !edge.wantErr && (tr.errCode != "" || vr.errCode != "") {
				t.Errorf("%s unexpected error: tree=%q(%s) vm=%q(%s)", edge.name, tr.errCode, tr.errMsg, vr.errCode, vr.errMsg)
			}
		}

		// Direct par.Range(0, math.MaxInt, ...) panic check inside recover!
		func() {
			defer func() {
				if r := recover(); r != nil {
					t.Errorf("REAL BUG: par.Range(0, math.MaxInt, ...) PANICKED: %v", r)
				}
			}()
			_, err := par.Range(0, math.MaxInt, par.Config{Workers: 1}, func(i int) (int, error) { return i, nil })
			if err == nil {
				t.Errorf("par.Range(0, math.MaxInt, ...) should fail cleanly")
			}
		}()

		// 5. par_map calling println inside workers: VM vs Tree stdout determinism & parity
		parPrintSrc := `module t
let xs = range(0, 32)
let _ = par_map(xs, |x: Int| {
  println("item", x)
  x
}, 4)
println("done")`
		for rep := 0; rep < 10; rep++ {
			trP, vrP := runInProcessPair(t, parPrintSrc, 500_000, 50, 0, false)
			if trP.stdout != vrP.stdout {
				t.Errorf("REAL BUG: par_map println stdout mismatch on rep=%d (VM worker writes directly to parent stdout without buffering!)\n  tree: %q\n  vm:   %q",
					rep, trunc(trP.stdout, 180), trunc(vrP.stdout, 180))
				break
			}
		}

		// 6. par_* with obligations + kernel_digest_sha256 parity
		parCertSrc := `module t
let primes = par_map([97, 101, 103, 107, 109, 113, 127, 131], |n: Int| {
  let r = is_prime(n)
  r.status
}, 4)
println(primes)`
		trC, vrC := runInProcessPair(t, parCertSrc, 1_000_000, 50, 0, false)
		assertDiffMatch(t, "par_map_certs_parity", trC, vrC)
	})

	t.Run("ToolingFmtDocBenchREPL", func(t *testing.T) {
		bin := buildNoetherBin(t)
		root := repoRoot(t)
		tmp := t.TempDir()

		// Helper to strip spans from AST JSON for structural equivalence checks.
		var stripSpans func(any) any
		stripSpans = func(v any) any {
			switch x := v.(type) {
			case map[string]any:
				out := make(map[string]any, len(x))
				for k, val := range x {
					if k == "Span" || k == "span" || k == "File" || k == "Path" || k == "Doc" {
						continue
					}
					out[k] = stripSpans(val)
				}
				return out
			case []any:
				out := make([]any, len(x))
				for i, val := range x {
					out[i] = stripSpans(val)
				}
				return out
			default:
				return v
			}
		}
		astJSON := func(file string) any {
			res := runRT(bin, root, 10*time.Second, nil, "ast", "--json", file)
			if res.exitCode != 0 {
				t.Errorf("ast --json failed for %s (exit=%d): %s", file, res.exitCode, res.stderr)
				return nil
			}
			var v any
			if err := json.Unmarshal([]byte(res.stdout), &v); err != nil {
				t.Errorf("ast --json invalid JSON for %s: %v", file, err)
				return nil
			}
			return stripSpans(v)
		}

		// 1. ALL 15 .noe files in examples/ + testdata/pass/: idempotency + AST equivalence
		allFiles := append(listNoeFiles(t, filepath.Join(root, "examples")), listNoeFiles(t, filepath.Join(root, "testdata", "pass"))...)
		if len(allFiles) < 15 {
			t.Errorf("expected at least 15 .noe files in examples/+testdata/pass/, got %d", len(allFiles))
		}
		for _, f := range allFiles {
			base := filepath.Base(f)
			origBytes, err := os.ReadFile(f)
			if err != nil {
				t.Fatalf("read %s: %v", f, err)
			}
			fmt1, bag1 := nfmt.Format(f, string(origBytes))
			if bag1 != nil && bag1.HasErrors() {
				t.Errorf("fmt failed on %s: %v", base, bag1.Items)
				continue
			}
			fmt2, bag2 := nfmt.Format(f, fmt1)
			if bag2 != nil && bag2.HasErrors() {
				t.Errorf("fmt(fmt()) failed on %s: %v", base, bag2.Items)
				continue
			}
			if fmt1 != fmt2 {
				t.Errorf("fmt NOT idempotent on %s", base)
			}
			// Verify AST equivalence before vs after formatting
			formattedPath := rtWriteFile(t, tmp, "fmt_"+base, []byte(fmt1))
			a1 := astJSON(f)
			a2 := astJSON(formattedPath)
			if a1 != nil && a2 != nil && !reflect.DeepEqual(a1, a2) {
				b1, _ := json.Marshal(a1)
				b2, _ := json.Marshal(a2)
				t.Errorf("fmt AST mismatch on %s\n  before: %s\n  after:  %s", base, trunc(string(b1), 240), trunc(string(b2), 240))
			}
		}

		// 2. Tricky fmt cases: comments, precedence, nested match/if/closures
		trickyCases := []struct {
			name string
			src  string
		}{
			{
				"comments_all_kinds",
				`// file header comment
module demo // trailing mod comment

/* block comment before fn */
fn foo(x: Int) -> Int {
  // leading inside fn
  let a = x + 1 // trailing let
  /* inline block */
  a * 2 // trailing tail
}
// trailing eof comment
`,
			},
			{
				"operator_precedence",
				`module demo
let a = 1 - (2 + 3)
let b = (1 + 2) * 3
let c = -(1 - 2)
let d = (2^3)^4
let e = 2^(3^4)
let f = (true => false) => true
let g = true => (false => true)
let h = true == (false == false)
let i = 1 + (2 - 3)
let j = (1 / 2) * 3
let k = 1 / (2 * 3)
`,
			},
			{
				"nested_match_if_closure",
				`module demo
fn f(x: Int) -> Int {
  let g = |y: Int| if y > 0 { match y { 1 => 10, v if v > 5 => v * 2, _ => y } } else { 0 }
  g(x)
}
`,
			},
			{
				"unicode_and_strings",
				`module demo
let s = "hello ∀x ∈ ℝ: x² ≥ 0, α + β = γ"
fn uc_ok(a: Int, b: Int) → Bool {
  (a ≠ b) ∧ (a ≤ b ∨ a ≥ b) ∧ ¬false ⇒ true
}
`,
			},
			{
				"imports_sorted_with_comments",
				`module demo
// z comment
import zmod // z trail
// a comment
import amod { b, a } // a trail
let x = 1
`,
			},
			{
				"empty_block_comment",
				`module demo
fn noop() {
  // intentionally empty
}
`,
			},
		}
		_ = os.WriteFile(filepath.Join(tmp, "amod.noe"), []byte("module amod\npub let a = 1\npub let b = 2\n"), 0o600)
		_ = os.WriteFile(filepath.Join(tmp, "zmod.noe"), []byte("module zmod\npub let z = 3\n"), 0o600)
		for _, tc := range trickyCases {
			f1, b1 := nfmt.Format(tc.name+".noe", tc.src)
			if b1 != nil && b1.HasErrors() {
				t.Errorf("tricky fmt %s failed: %v", tc.name, b1.Items)
				continue
			}
			f2, b2 := nfmt.Format(tc.name+".noe", f1)
			if b2 != nil && b2.HasErrors() {
				t.Errorf("tricky fmt(fmt()) %s failed: %v", tc.name, b2.Items)
				continue
			}
			if f1 != f2 {
				t.Errorf("tricky fmt %s NOT idempotent:\n--- f1 ---\n%s\n--- f2 ---\n%s", tc.name, f1, f2)
			}
			p1 := rtWriteFile(t, tmp, "tricky1_"+tc.name+".noe", []byte(tc.src))
			p2 := rtWriteFile(t, tmp, "tricky2_"+tc.name+".noe", []byte(f1))
			if tc.name == "imports_sorted_with_comments" {
				// Imports are canonically reordered (amod before zmod, { a, b } sorted),
				// so compare only idempotency + that both parse and contain the sorted imports.
				if !strings.Contains(f1, "import amod { a, b }") || strings.Index(f1, "import amod") > strings.Index(f1, "import zmod") {
					t.Errorf("tricky fmt %s did not sort imports properly:\n%s", tc.name, f1)
				}
				continue
			}
			if !reflect.DeepEqual(astJSON(p1), astJSON(p2)) {
				t.Errorf("tricky fmt %s changed AST!\n--- orig ---\n%s\n--- fmt ---\n%s", tc.name, tc.src, f1)
			}
		}

		// 3. fmt --write on invalid syntax must exit non-zero and NOT corrupt file
		invalidOrig := "module bad\nfn broken( { let = }\n"
		invalidPath := rtWriteFile(t, tmp, "invalid.noe", []byte(invalidOrig))
		fmtBad := runRT(bin, root, 5*time.Second, nil, "fmt", "--write", invalidPath)
		if fmtBad.exitCode == 0 {
			t.Errorf("fmt --write on invalid syntax unexpectedly exited 0")
		}
		afterBytes, _ := os.ReadFile(invalidPath)
		if string(afterBytes) != invalidOrig {
			t.Errorf("fmt --write CORRUPTED invalid file! got=%q", string(afterBytes))
		}

		// 4. noether doc
		for _, dc := range []struct {
			name     string
			args     []string
			wantExit int
			wantJSON bool
		}{
			{"builtins_json", []string{"doc", "--json", "builtins"}, 0, true},
			{"single_builtin_json", []string{"doc", "--json", "par_map"}, 0, true},
			{"file_json", []string{"doc", "--json", filepath.Join(root, "examples", "01_collatz_sieve.noe")}, 0, true},
			{"dir_json", []string{"doc", "--json", filepath.Join(root, "testdata", "pass")}, 0, true},
			{"missing_file", []string{"doc", filepath.Join(tmp, "does_not_exist.noe")}, 1, false},
			{"missing_builtin", []string{"doc", "definitely_not_a_builtin_xyz"}, 1, false},
			{"builtins_text", []string{"doc", "builtins"}, 0, false},
		} {
			res := runRT(bin, root, 10*time.Second, nil, dc.args...)
			if res.exitCode != dc.wantExit {
				t.Errorf("doc %s exit=%d want=%d stderr=%s", dc.name, res.exitCode, dc.wantExit, res.stderr)
			}
			if dc.wantJSON {
				var v any
				if err := json.Unmarshal([]byte(res.stdout), &v); err != nil {
					t.Errorf("doc %s invalid JSON: %v\nstdout=%s", dc.name, err, trunc(res.stdout, 200))
				}
			}
		}
		emptyDir := filepath.Join(tmp, "empty_doc_dir")
		_ = os.MkdirAll(emptyDir, 0o755)
		emptyDocRes := runRT(bin, root, 5*time.Second, nil, "doc", "--json", emptyDir)
		if emptyDocRes.exitCode != 0 {
			t.Errorf("doc empty dir exit=%d stderr=%s", emptyDocRes.exitCode, emptyDocRes.stderr)
		} else {
			var v any
			if err := json.Unmarshal([]byte(emptyDocRes.stdout), &v); err != nil {
				t.Errorf("doc empty dir invalid JSON: %v", err)
			}
		}
		badDocRes := runRT(bin, root, 5*time.Second, nil, "doc", "--json", invalidPath)
		if badDocRes.exitCode == 0 {
			t.Errorf("doc syntax error file unexpectedly exited 0")
		}

		// 5. noether bench (--engine=vm/tree/all, --workers, --json even when program prints!)
		benchFile := rtWriteFile(t, tmp, "noisy_bench.noe", []byte(`module b
println("NOISY_TOP_LEVEL_STDOUT")
fn add(a: Int, b: Int) -> Int { a + b }
bench "add_loop" {
  let mut s = 0
  for i in 0..100 {
    s = add(s, i)
  }
  s
}
`))
		for _, bc := range []struct {
			name string
			args []string
		}{
			{"vm", []string{"bench", "--engine=vm", "--runs=2", "--json", benchFile}},
			{"tree", []string{"bench", "--engine=tree", "--runs=2", "--json", benchFile}},
			{"all", []string{"bench", "--engine=all", "--runs=2", "--json", benchFile}},
			{"workers", []string{"bench", "--engine=vm", "--workers=1,2", "--runs=2", "--json", benchFile}},
		} {
			res := runRT(bin, root, 15*time.Second, nil, bc.args...)
			if res.exitCode != 0 {
				t.Errorf("bench %s exit=%d stderr=%s", bc.name, res.exitCode, res.stderr)
				continue
			}
			var v map[string]any
			if err := json.Unmarshal([]byte(res.stdout), &v); err != nil {
				t.Errorf("bench %s invalid JSON (stdout polluted?): %v\nstdout=%q", bc.name, err, res.stdout)
			}
		}
		for _, badB := range []struct {
			name string
			args []string
		}{
			{"bad_workers_0", []string{"bench", "--workers=0", benchFile}},
			{"bad_workers_neg", []string{"bench", "--workers=-1", benchFile}},
			{"bad_engine", []string{"bench", "--engine=bogus", benchFile}},
			{"bad_runs", []string{"bench", "--runs=0", benchFile}},
		} {
			res := runRT(bin, root, 5*time.Second, nil, badB.args...)
			if res.exitCode != 2 {
				t.Errorf("bench %s exit=%d want=2 stderr=%s", badB.name, res.exitCode, res.stderr)
			}
		}

		// 6. REPL :fmt, :engine switching, error recovery
		replInput := strings.Join([]string{
			":engine",
			"let x = 10 + 20",
			"x * 2",
			":engine tree",
			"x + 5",
			":engine bogus",
			"1 / 0",
			"let = broken",
			":engine vm",
			"x + 7",
			":fmt let   y=1+2",
			":fmt",
			":quit",
		}, "\n") + "\n"
		var replOut bytes.Buffer
		err := repl.StartWithVMOptions(strings.NewReader(replInput), &replOut, eval.Options{MaxSteps: 100_000, MaxDepth: 50}, "vm", func(eopts eval.Options) vm.Options {
			dc, dn, da := eval.NewVMDomainBridge(eopts)
			return vm.Options{
				MaxSteps:    eopts.MaxSteps,
				MaxDepth:    eopts.MaxDepth,
				Stdout:      eopts.Stdout,
				DomainCall:  dc,
				DomainNode:  dn,
				DomainArith: da,
			}
		})
		if err != nil {
			t.Errorf("REPL returned error: %v", err)
		}
		ro := replOut.String()
		for _, want := range []string{"engine: vm", "60", "engine: tree", "35", "unknown engine", "37", "let y = 1 + 2"} {
			if !strings.Contains(ro, want) {
				t.Errorf("REPL output missing %q\nfull output:\n%s", want, ro)
			}
		}
	})
}

func trunc(s string, n int) string {
	if len(s) <= n {
		return s
	}
	return s[:n] + "..."
}

var _ = kernel.StatusProved

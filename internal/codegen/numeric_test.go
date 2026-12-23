package codegen

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"testing"
)

// ---- reference interpreter + WASM runner helpers ----

var (
	refOnce sync.Once
	refPath string
	refErr  error
)

// refInterp returns the reference interpreter: bin/noether when present, else a CGO-free build in a temp dir.
func refInterp(t *testing.T) string {
	t.Helper()
	refOnce.Do(func() {
		root := repoRoot(t)
		if p := filepath.Join(root, "bin", "noether"); fileOK(p) {
			refPath = p
			return
		}
		dir, err := os.MkdirTemp("", "noether-ref-*")
		if err != nil {
			refErr = err
			return
		}
		refPath = filepath.Join(dir, "noether")
		cmd := exec.Command("go", "build", "-o", refPath, "./cmd/noether")
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
		if out, err := cmd.CombinedOutput(); err != nil {
			refErr = &buildError{string(out)}
		}
	})
	if refErr != nil {
		t.Fatalf("no reference interpreter: %v", refErr)
	}
	return refPath
}

type buildError struct{ s string }

func (b *buildError) Error() string { return b.s }

func fileOK(p string) bool { _, err := os.Stat(p); return err == nil }

type outcome struct {
	stdout, stderr string
	exit           int
}

func (o outcome) errClass() string {
	if strings.Contains(o.stderr, "error[") || strings.Contains(o.stderr, "panic:") {
		return "error"
	}
	return "none"
}

func runRef(t *testing.T, file string) outcome {
	t.Helper()
	cmd := exec.Command(refInterp(t), "run", file)
	cmd.Dir = filepath.Dir(file)
	cmd.Env = append(os.Environ(), "NOETHER_LEDGER=off")
	return runCmdOutcome(t, cmd)
}

func runCmdOutcome(t *testing.T, cmd *exec.Cmd) outcome {
	t.Helper()
	var so, se bytes.Buffer
	cmd.Stdout, cmd.Stderr = &so, &se
	err := cmd.Run()
	o := outcome{stdout: so.String(), stderr: se.String()}
	if ee, ok := err.(*exec.ExitError); ok {
		o.exit = ee.ExitCode()
	} else if err != nil {
		t.Fatalf("run %v: %v", cmd.Args, err)
	}
	return o
}

func runNative(t *testing.T, goSrc string) outcome {
	t.Helper()
	bin := filepath.Join(t.TempDir(), "prog")
	if err := BuildGoBinary(goSrc, bin); err != nil {
		t.Fatalf("native build: %v\n%s", err, goSrc)
	}
	return runCmdOutcome(t, exec.Command(bin))
}

// wasmExec returns Go's node-based wasm launcher, or "" when node / the launcher is unavailable.
func wasmExec(t *testing.T) string {
	t.Helper()
	if _, err := exec.LookPath("node"); err != nil {
		return ""
	}
	out, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		return ""
	}
	p := filepath.Join(strings.TrimSpace(string(out)), "lib", "wasm", "go_js_wasm_exec")
	if !fileOK(p) {
		return ""
	}
	return p
}

// checkAgainstInterpreter compiles file with codegen and demands: (1) the native Go binary and the
// GOOS=js GOARCH=wasm build (run under node when available) agree with each other, and (2) both agree
// with 'noether run' on stdout, exit code and stderr class. want, when non-empty, pins the exact stdout.
func checkAgainstInterpreter(t *testing.T, file, want string) Result {
	t.Helper()
	res, err := EmitGo(file)
	if err != nil {
		t.Fatalf("EmitGo(%s): %v", file, err)
	}
	if res.CodegenStatus != "CHECKED" || res.SourceStatus != "CHECKED" {
		t.Fatalf("status must stay CHECKED, got %s/%s", res.SourceStatus, res.CodegenStatus)
	}
	ref := runRef(t, file)
	nat := runNative(t, res.GoSource)
	if nat.stdout != ref.stdout || nat.exit != ref.exit || nat.errClass() != ref.errClass() {
		t.Fatalf("native diverges from interpreter\n native: %+v\n interp: %+v", nat, ref)
	}
	if want != "" && nat.stdout != want {
		t.Fatalf("stdout\n got: %q\nwant: %q", nat.stdout, want)
	}
	wasm := filepath.Join(t.TempDir(), "prog.wasm")
	if err := BuildWASM(res.GoSource, wasm); err != nil {
		t.Fatalf("BuildWASM: %v", err)
	}
	if b, err := os.ReadFile(wasm); err != nil || len(b) < 8 || string(b[:4]) != "\x00asm" {
		t.Fatalf("not a wasm module (err=%v)", err)
	}
	if runner := wasmExec(t); runner != "" {
		w := runCmdOutcome(t, exec.Command(runner, wasm))
		if w.stdout != nat.stdout || w.exit != nat.exit || w.errClass() != nat.errClass() {
			t.Fatalf("wasm diverges from native\n wasm:   %+v\n native: %+v", w, nat)
		}
	} else {
		t.Log("node / go_js_wasm_exec unavailable: wasm built but not executed")
	}
	return res
}

func writeNoe(t *testing.T, dir, name, src string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

// ---- exact Rat ----

const ratProgram = `let a = 1/3
let b = 6/3
let c: Rat = 3
println(a, b, c, a + b, a * 3, 0.1 + 0.2, 0.5, 1/3 == 2/6, a < b, -a, a - b, 7/2, 2^10, 2^(-2), (1/3) ^ 2)
assert_eq(0.1 + 0.2, 0.3)
assert_eq(1 / 3 * 3, 1)
println(floor(7/2), ceil(7/2), to_float(1/4), abs(-1/3), min(1/2, 1/3), max(1/2, 1), floor(-7/2), ceil(-7/2), int(-7/2))
println(str(1/3), len([1/2, 3]))
let l = [1/2, 3, 1]
println(l)
type P = { x: Rat, y: Int }
let p = P { x: 1/2, y: 3 }
println(p, p.x + 1)
assert_eq(p, P { x: 2/4, y: 3 })
fn half(x: Rat) -> Rat { x / 2 }
println(half(3), half(1/3), num(6/4), den(6/4), rat(3, 6), rat(5))
fn halves(n: Int) -> Rat { n / 2 }
println(halves(7), 1/3 + 0.5, 3 / 4 * 4)
let mut acc: Rat = 0
for i in 1..=10 { acc = acc + i / 2 }
println(acc)
println(1/0.5, 0.25 * 4, 1e-3, 2.5e+3)
`

const ratWant = "1/3 2 3 7/3 1 3/10 1/2 true true -1/3 -5/3 7/2 1024 1/4 1/9\n3 4 0.25 1/3 1/3 1 -4 -3 -3\n1/3 2\n[1/2, 3, 1]\nP { x: 1/2, y: 3 } 3/2\n3/2 1/6 3 2 1/2 5\n7/2 5/6 3\n55/2\n2 1 1/1000 2500\n"

func TestRatExactAgainstInterpreter(t *testing.T) {
	t.Parallel()
	checkAgainstInterpreter(t, writeNoe(t, t.TempDir(), "rat.noe", ratProgram), ratWant)
}

// ---- Complex ----

const complexProgram = `let z = complex(1, 2)
let w = complex(1/2, 3)
println(z, w, z * w, z + w, z - w, z / w, c_re(z), c_im(z), c_conj(z), c_abs2(complex(3, 4)))
println(z == complex(1, 2), z != w, complex(3, 0), complex(0, 5), complex(1, -2), z + 1, 2 * z, z - z, z ^ 3, z ^ (-2), z ^ 0)
let f = complex_f64(1.5f, 2.0f)
let g2 = complex_f64(3.0f, -1.0f)
println(f, f * g2, complex_f64(1.0f, 2.0f) / complex_f64(3.0f, 4.0f), f + g2, f - g2, f ^ g2, f + complex_f64(1.0f, 0.0f), 2.0f * f)
println(c_re(f), c_im(f), c_conj(f), c_abs2(f), c_abs(f), c_arg(f), c_sqrt(f), sqrt(g2))
println(f == g2, f == f, complex_f64(0.0f, 0.0f), complex_f64(1.0e10f, 1.0e-10f))
let zs = [z, w]
println(zs, len(zs))
type Q = { a: Complex[Rat], b: Complex[Float] }
let q = Q { a: z, b: f }
println(q)
assert_eq(q, Q { a: complex(1, 2), b: complex_f64(1.5f, 2.0f) })
fn sq(c: Complex[Rat]) -> Complex[Rat] { c * c }
println(sq(z), sq(complex(0, 1)))
let u = complex(0, 1)
println(u * u == complex(-1, 0))
`

const complexWant = "1+2i 1/2+3i -11/2+4i 3/2+5i 1/2-1i 26/37-8/37i 1 2 1-2i 25\ntrue true 3 5i 1-2i 2+2i 2+4i 0 -11-2i -3/25-4/25i 1\n1.5+2i 6.5+4.5i 0.44+0.08i 4.5+1i -1.5+3i -11.475082770934767+37.79096053735996i 2.5+2i 3+4i\n1.5 2 1.5-2i 6.25 2.5 0.9272952180016122 1.4142135623730951+0.7071067811865475i 1.755317301824428-0.28484878459314106i\nfalse true 0 1e+10+1e-10i\n[1+2i, 1/2+3i] 2\nQ { a: 1+2i, b: 1.5+2i }\n-3+4i -1\ntrue\n"

func TestComplexAgainstInterpreter(t *testing.T) {
	t.Parallel()
	checkAgainstInterpreter(t, writeNoe(t, t.TempDir(), "complex.noe", complexProgram), complexWant)
}

// Transcendental complex functions: native Go matches the interpreter bit for bit, but math.Exp & co. have
// amd64 assembly while GOARCH=wasm runs the pure-Go versions, which may differ in the last ulp.
// The wasm build is therefore compared after rounding every float to 12 significant digits.
func TestComplexTranscendentalWasmWithinUlps(t *testing.T) {
	t.Parallel()
	src := "let f = complex_f64(1.5f, 2.0f)\nprintln(c_exp(f), c_exp(complex_f64(0.0f, 1.0f)), c_arg(f))\n"
	file := writeNoe(t, t.TempDir(), "cx_tr.noe", src)
	res, err := EmitGo(file)
	if err != nil {
		t.Fatal(err)
	}
	ref, nat := runRef(t, file), runNative(t, res.GoSource)
	if nat != ref {
		t.Fatalf("native diverges from interpreter\n native: %+v\n interp: %+v", nat, ref)
	}
	runner := wasmExec(t)
	if runner == "" {
		t.Skip("node unavailable")
	}
	wasm := filepath.Join(t.TempDir(), "p.wasm")
	if err := BuildWASM(res.GoSource, wasm); err != nil {
		t.Fatal(err)
	}
	w := runCmdOutcome(t, exec.Command(runner, wasm))
	if w.exit != 0 || normFloats(w.stdout) != normFloats(nat.stdout) {
		t.Fatalf("wasm %q vs native %q (beyond 12 significant digits)", w.stdout, nat.stdout)
	}
}

var floatTok = regexp.MustCompile(`[0-9]+\.[0-9]+(?:e[+-]?[0-9]+)?`)

func normFloats(s string) string {
	return floatTok.ReplaceAllStringFunc(s, func(m string) string {
		f, err := strconv.ParseFloat(m, 64)
		if err != nil {
			return m
		}
		return strconv.FormatFloat(f, 'g', 12, 64)
	})
}

// ---- Qty / units ----

const qtyProgram = `let d: Qty[L] = 500 [m]
let k = 2 [km]
println(d, k, d + k, d * 2, d / k, d * d, k to [m], d to [km], 3 [kg] * 2 [m/s^2], 1.5 [m], 2.5f [m])
println(d > k, d == 500 [m], d < k, d != k, d <= d, d >= k)
let e: Qty[M*L^2*T^-2] = 5 [J]
println(e, 1 [N] * 1 [m], 10 [m] / 2 [s], (10 [m]) ^ 2, e to [kJ], e to [eV])
let total = d + d
let total_km = total to [km]
assert_eq(total_km, 1 [km])
println(total_km, abs(-d), -d, min(d, k), max(d, k))
let v = 10 [m] / 2 [s]
println(v * 2 [s], (3 [m]) / (1.5 [m]))
fn kinetic(m: Qty[Float, M], v: Qty[Float, L/T]) -> Qty[Float, M*L^2*T^-2] { m * v * v / 2.0f }
println(kinetic(2.0f [kg], 3.0f [m/s]))
let fs = 2.5f [m]
println(fs * 2.0f, fs + fs, fs to [cm], 1.5f [km] to [m])
let qs = [1 [m], 2 [m], 3 [km]]
println(qs, len(qs), qs[2], qs[2] to [m])
type Rec = { len: Qty[L], n: Int }
let rr = Rec { len: 3 [m], n: 1 }
println(rr, rr.len)
println((2 [m]) ^ 3)
`

const qtyWant = "500 [m] 2000 [km] 2500 [L^1] 1000 [L^1] 1/4 250000 [L^2] 2000 [m] 1/2 [km] 6 [M^1 L^1 T^-2] 3/2 [m] 2.5 [m]\n" +
	"false true true true true false\n" +
	"5 [J] 1 [M^1 L^2 T^-2] 5 [L^1 T^-1] 100 [L^2] 1/200 [kJ] 25000000000000000000000000000/801088317 [eV]\n" +
	"1 [km] 500 [m] -500 [m] 500 [m] 2000 [km]\n10 [L^1] 2\n9 [M^1 L^2 T^-2]\n5 [L^1] 5 [L^1] 250 [cm] 1500 [m]\n" +
	"[1 [m], 2 [m], 3000 [km]] 3 3000 [km] 3000 [m]\nRec { len: 3 [m], n: 1 } 3 [m]\n8 [L^3]\n"

func TestQtyUnitsAgainstInterpreter(t *testing.T) {
	t.Parallel()
	checkAgainstInterpreter(t, writeNoe(t, t.TempDir(), "qty.noe", qtyProgram), qtyWant)
}

const unitDeclProgram = `let t = 90 [min]
println(t, t to [hr], t to [s], t / 3)
unit furlong = 201168/1000 * m
println(2 [furlong] to [m], 1 [furlong] + 3 [m])
`

func TestUserUnitDeclarationsAgainstInterpreter(t *testing.T) {
	t.Parallel()
	checkAgainstInterpreter(t, writeNoe(t, t.TempDir(), "units.noe", unitDeclProgram),
		"5400 [min] 3/2 [hr] 5400 [s] 1800 [T^1]\n50292/125 [m] 25521/125 [L^1]\n")
}

// Programs on which the interpreter itself fails at runtime must fail the compiled program the same way
// (exit 1, error class on stderr, identical stdout before the failure).
func TestExactNumberDivZeroRefusedStatically(t *testing.T) {
	// The type checker's verification conditions refuse Rat division by a possibly-zero divisor, so codegen
	// never has to compile it; the program is rejected, not miscompiled.
	if _, err := EmitGoSource("dz.noe", "fn d(a: Rat, b: Rat) -> Rat { a / b }\nprintln(d(1/2, 0))\n"); err == nil {
		t.Fatal("expected division by a possibly-zero Rat to be rejected")
	}
}

func TestExactNumberRuntimeErrorsMatchInterpreter(t *testing.T) {
	cases := map[string]string{
		"complex_neg":     "println(\"before\")\nprintln(-complex(1, 2))\n",
		"complex_div":     "println(complex(1, 2) / complex(0, 0))\n",
		"complex_f64_div": "println(1)\nprintln(complex_f64(1.0f, 2.0f) / complex_f64(0.0f, 0.0f))\n",
		"rat_assert":      "assert_eq(1/3, 2/6)\nprintln(\"ok\")\nassert_eq(1/3, 1/4)\nprintln(\"never\")\n",
		"qty_assert":      "assert_eq(1 [km], 1000 [m])\nprintln(\"ok\")\nassert_eq(1 [km], 999 [m])\n",
		"int_pow_neg":     "println(2 ^ (-1))\nfn p(n: Int) -> Rat { 2 ^ n }\nprintln(p(3))\n",
	}
	for name, src := range cases {
		name, src := name, src
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			res, err := EmitGoSource(name+".noe", src)
			if err != nil {
				t.Fatalf("EmitGoSource: %v", err)
			}
			file := writeNoe(t, t.TempDir(), name+".noe", src)
			ref := runRef(t, file)
			nat := runNative(t, res.GoSource)
			if nat.stdout != ref.stdout || nat.exit != ref.exit || nat.errClass() != ref.errClass() {
				t.Fatalf("native diverges from interpreter\n native: %+v\n interp: %+v", nat, ref)
			}
		})
	}
}

// ---- local imports ----

func TestLocalImportsMergeIntoOneProgram(t *testing.T) {
	dir := t.TempDir()
	writeNoe(t, dir, "geometry/shapes.noe", `type Pt = { x: Rat, y: Rat }
pub fn mid(a: Pt, b: Pt) -> Pt { Pt { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 } }
pub fn sq(x: Rat) -> Rat { x * x }
println("shapes loaded")
`)
	writeNoe(t, dir, "units.noe", `pub fn speed(d: Qty[Float, L], t: Qty[Float, T]) -> Qty[Float, L/T] { d / t }
`)
	writeNoe(t, dir, "cx.noe", `pub fn rot(z: Complex[Rat]) -> Complex[Rat] { z * complex(0, 1) }
`)
	writeNoe(t, dir, "util.noe", `import "units"
import "cx"
pub let base = 10
pub fn twice(n: Int) -> Int { n * 2 }
`)
	main := writeNoe(t, dir, "main.noe", `import "geometry/shapes"
import util
import "units"
import "cx"
let m = mid(Pt { x: 1, y: 2 }, Pt { x: 4, y: 7/2 })
println(m, sq(m.x), twice(base))
println(speed(100.0f [m], 8.0f [s]))
println(rot(complex(3, 4)), rot(rot(complex(3, 4))))
`)
	res := checkAgainstInterpreter(t, main, "shapes loaded\nPt { x: 5/2, y: 11/4 } 25/4 20\n12.5 [L^1 T^-1]\n-4+3i -3-4i\n")
	if want := []string{"geometry/shapes.noe", "units.noe", "cx.noe", "util.noe", "main.noe"}; strings.Join(res.Modules, ",") != strings.Join(want, ",") {
		t.Fatalf("modules = %v, want %v", res.Modules, want)
	}
	if !strings.Contains(res.SourceBundle, "// ---- module geometry/shapes.noe ----") || len(res.SourceSHA256) != 64 {
		t.Fatalf("bundle not stamped: %q", res.SourceBundle)
	}
	// The digest covers imported modules: editing a dependency changes it.
	res2 := res
	writeNoe(t, dir, "units.noe", `pub fn speed(d: Qty[Float, L], t: Qty[Float, T]) -> Qty[Float, L/T] { d / t / 1.0f }
`)
	res2, err := EmitGo(main)
	if err != nil {
		t.Fatal(err)
	}
	if res2.SourceSHA256 == res.SourceSHA256 {
		t.Fatal("source digest must change when an imported module changes")
	}
	b, mods, err := SourceBundle(main)
	if err != nil || string(b) != res2.SourceBundle || len(mods) != 5 {
		t.Fatalf("SourceBundle mismatch: err=%v mods=%v", err, mods)
	}
}

func TestImportRejections(t *testing.T) {
	dir := t.TempDir()
	writeNoe(t, dir, "lib.noe", "pub fn double(x: Int) -> Int { x * 2 }\npub let base = 10\n")
	cases := []struct{ name, src, wantSub string }{
		{"shadowed_fn", "import lib\nfn double(x: Int) -> Int { x * 3 }\nprintln(double(2))\n", "defined in both"},
		{"shadowed_binding", "import lib\nlet base = 99\nprintln(base)\n", "defined in both"},
		{"alias", "import \"lib\" as L\nprintln(1)\n", "alias"},
		{"missing", "import nothere\nprintln(1)\n", "not found"},
	}
	for _, c := range cases {
		p := writeNoe(t, dir, c.name+".noe", c.src)
		_, err := EmitGo(p)
		if err == nil || !strings.Contains(err.Error(), c.wantSub) {
			t.Errorf("%s: err = %v, want substring %q", c.name, err, c.wantSub)
		}
	}
	// Import cycles are reported by the loader, never compiled.
	writeNoe(t, dir, "cyc_a.noe", "import cyc_b\nprintln(1)\n")
	writeNoe(t, dir, "cyc_b.noe", "import cyc_a\nprintln(2)\n")
	if _, err := EmitGo(filepath.Join(dir, "cyc_a.noe")); err == nil || !strings.Contains(err.Error(), "cycle") {
		t.Errorf("cycle: err = %v", err)
	}
	// In-memory sources have no directory: filesystem imports stay sandboxed.
	if _, err := EmitGoSource("mem.noe", "import lib\nprintln(1)\n"); err == nil {
		t.Error("EmitGoSource must refuse filesystem imports")
	}
}

// ---- honesty: unsupported constructs stay rejected, programs outside the new features are unchanged ----

func TestExactNumberUnsupportedStaysRejected(t *testing.T) {
	cases := map[string]string{
		"sqrt_rat":          "println(sqrt(1/2))\n",
		"c_abs_exact":       "println(c_abs(complex(3, 4)))\n",
		"c_exp_exact":       "println(c_exp(complex(0, 1)))\n",
		"bare_complex_type": "fn f(z: Complex) -> Complex { z }\nprintln(1)\n",
		"complex_interval":  "println(complex_iv(1, 2))\n",
		"deg_unit":          "println(90 [deg])\n",
		"dimensionless_qty": "println(3 [rad])\n",
		"rat_mod":           "println((1/2) % 2)\n",
		"sym":               "sym x\nprintln(1)\n",
		"int_big_rat":       "println(123456789012345678901234567890 / 3)\n",
		"adt":               "type S = Circle(Rat) | Rect(Rat, Rat)\nprintln(1)\n",
		"closure":           "let f = |x: Rat| x + 1\nprintln(f(1))\n",
	}
	for name, src := range cases {
		if _, err := EmitGoSource(name+".noe", src); err == nil {
			t.Errorf("%s: expected an error, got success", name)
		}
	}
}

func TestExtendedRuntimeOnlyLinkedWhenUsed(t *testing.T) {
	plain, err := EmitGoSource("plain.noe", "type P = { x: Int }\nlet p = P { x: 1 }\nprintln(p, [1, 2], 1.5f, range(0, 3))\n")
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range []string{"noebig", "noeCx", "noeQty", "noeEqX", "math/big"} {
		if strings.Contains(plain.GoSource, m) {
			t.Errorf("a program without Rat/Complex/Qty must not link the extended runtime (found %q)", m)
		}
	}
	rich, err := EmitGoSource("rich.noe", "println(1/3)\n")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(rich.GoSource, "math/big") || !strings.Contains(rich.GoSource, "Epistemic status: CHECKED") {
		t.Error("a Rat program must link math/big and stay stamped CHECKED")
	}
	for _, bad := range []string{"\"noether/", "github.com/", "golang.org/", "\"C\""} {
		if strings.Contains(rich.GoSource, bad) {
			t.Fatalf("generated source depends on a non-stdlib package: %s", bad)
		}
	}
}

func TestExtendedProgramsAreDeterministic(t *testing.T) {
	file := writeNoe(t, t.TempDir(), "d.noe", ratProgram)
	a, err := EmitGo(file)
	if err != nil {
		t.Fatal(err)
	}
	b, _ := EmitGo(file)
	if a.GoSHA256 != b.GoSHA256 {
		t.Fatal("codegen for Rat programs is not deterministic")
	}
}

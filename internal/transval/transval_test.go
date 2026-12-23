package transval

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"

	"noether/internal/codegen"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

var (
	binOnce sync.Once
	binPath string
	binErr  error
)

// noetherBin returns the reference interpreter: bin/noether if present, else a
// fresh CGO-free build of ./cmd/noether in a temp dir (nothing in the repo is touched).
func noetherBin(t *testing.T) string {
	t.Helper()
	binOnce.Do(func() {
		_, f, _, _ := runtime.Caller(0)
		root := filepath.Join(filepath.Dir(f), "..", "..")
		if p := filepath.Join(root, "bin", "noether"); fileExists(p) {
			binPath = p
			return
		}
		dir, err := os.MkdirTemp("", "noether-ref-*")
		if err != nil {
			binErr = err
			return
		}
		binPath = filepath.Join(dir, "noether")
		cmd := exec.Command("go", "build", "-o", binPath, "./cmd/noether")
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
		if out, err := cmd.CombinedOutput(); err != nil {
			binErr = &buildErr{string(out)}
		}
	})
	if binErr != nil {
		t.Fatalf("cannot obtain reference interpreter: %v", binErr)
	}
	return binPath
}

type buildErr struct{ s string }

func (b *buildErr) Error() string { return b.s }

func fileExists(p string) bool { _, err := os.Stat(p); return err == nil }

func write(t *testing.T, dir, name, src string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

const fibSrc = "fn fib(n: Int) -> Int {\n  if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }\n}\nassert_eq(fib(10), 55)\nprintln(fib(10))\n"

var batchCases = []struct{ name, src, wantOut string }{
	{"recursion.noe", fibSrc, "55\n"},
	{"while_for.noe", "let mut s = 0\nlet mut i = 0\nwhile i < 5 { i = i + 1\n s = s + i }\nfor j in 0..4 { s = s + j }\nfor k in [100, 200] { s = s + k }\nprintln(s)\n", "321\n"},
	{"if_else.noe", "fn sign(n: Int) -> String { if n < 0 { \"neg\" } else if n == 0 { \"zero\" } else { \"pos\" } }\nprintln(sign(-3), sign(0), sign(9))\n", "neg zero pos\n"},
	{"strings.noe", "let a = \"foo\"\nprintln(a + \"bar\", len(\"héllo\"), a < \"zzz\")\n", "foobar 5 true\n"},
	{"floats.noe", "let x = 0.1f + 0.2f\nprintln(x, sqrt(2.0f), pow(2.0f, 10), 1e6f, 7.0f / 2.0f)\n", "0.30000000000000004 1.4142135623730951 1024 1e+06 3.5\n"},
	{"lists.noe", "let xs = [3, 1, 2]\nlet ys = push(xs, 9)\nprintln(xs, ys, len(ys), ys[3])\n", "[3, 1, 2] [3, 1, 2, 9] 4 9\n"},
	{"multi_fn.noe", "fn sq(x: Int) -> Int { x * x }\nfn sum_sq(a: Int, b: Int) -> Int { sq(a) + sq(b) }\nfn hyp2(a: Int, b: Int) -> Int { sum_sq(a, b) }\nprintln(hyp2(3, 4))\n", "25\n"},
	{"assert_eq_ok.noe", "assert_eq(2 + 2, 4)\nassert_eq(\"a\" + \"b\", \"ab\")\nassert_eq([1, 2], [1, 2])\nprintln(\"asserts ok\")\n", "asserts ok\n"},
	{"records.noe", "type P = { x: Int, y: Float }\nlet p = P { x: 2, y: 0.5f }\nprintln(p, p.x)\n", "P { x: 2, y: 0.5 } 2\n"},
	{"failing_assert_same_failure.noe", "println(\"before\")\nassert_eq(1, 2)\nprintln(\"never\")\n", "before\n"},
}

func TestValidateSingleCheckedWithPackageAndWASM(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	f := write(t, dir, "fib.noe", fibSrc)
	pkgPath := filepath.Join(dir, "fib.pkg.json")
	rep, err := Validate(bin, f, pkgPath)
	if err != nil {
		t.Fatalf("Validate: %v (%+v)", err, rep)
	}
	if !rep.Equivalent || rep.VerifiedStatus != kernel.StatusChecked {
		t.Fatalf("want equivalent CHECKED, got %+v", rep)
	}
	if rep.VerifiedStatus == kernel.StatusProved {
		t.Fatal("bounded validation must never claim PROVED")
	}
	if rep.RefOutput != "55\n" || rep.CompiledOutput != "55\n" || rep.RefExit != 0 || rep.CompiledExit != 0 {
		t.Fatalf("unexpected observation: %+v", rep)
	}
	for _, d := range []string{rep.SourceSHA256, rep.GoSHA256, rep.BinarySHA256} {
		if len(d) != 64 {
			t.Fatalf("missing SHA-256 digest in %+v", rep)
		}
	}
	pkg, err := pkgcert.ReadJSON(pkgPath)
	if err != nil || pkgcert.Verify(pkg) != nil {
		t.Fatalf("sealed package invalid: %v", err)
	}
	if pkg.OverallStatus != kernel.StatusChecked {
		t.Fatalf("package status = %s, want CHECKED", pkg.OverallStatus)
	}
	// The same Go must also cross-compile to WebAssembly.
	cg, err := codegen.EmitGo(f)
	if err != nil {
		t.Fatal(err)
	}
	if cg.GoSHA256 != rep.GoSHA256 {
		t.Fatal("Go digest in report does not match codegen output")
	}
	if err := codegen.BuildWASM(cg.GoSource, filepath.Join(dir, "fib.wasm")); err != nil {
		t.Fatalf("wasm: %v", err)
	}
}

func TestValidateBatchMultiCaseAllChecked(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	var files []string
	for _, c := range batchCases {
		files = append(files, write(t, dir, c.name, c.src))
	}
	out := filepath.Join(dir, "pkgs")
	br, err := ValidateBatch(bin, files, out)
	if err != nil {
		t.Fatal(err)
	}
	if br.Total != len(batchCases) || br.Checked != len(batchCases) || br.Refuted != 0 || br.Unknown != 0 || br.OverallStatus != kernel.StatusChecked {
		t.Fatalf("batch = total %d checked %d refuted %d unknown %d overall %s\n%+v", br.Total, br.Checked, br.Refuted, br.Unknown, br.OverallStatus, br.Reports)
	}
	if len(br.BatchSHA256) != 64 {
		t.Fatalf("bad batch digest %q", br.BatchSHA256)
	}
	for i, c := range batchCases {
		r := br.Reports[i]
		if filepath.Base(r.File) != c.name {
			t.Fatalf("report %d out of order: %s", i, r.File)
		}
		if r.VerifiedStatus != kernel.StatusChecked || !r.Equivalent {
			t.Errorf("%s: %s %s", c.name, r.VerifiedStatus, r.Detail)
		}
		if r.RefOutput != c.wantOut || r.CompiledOutput != c.wantOut {
			t.Errorf("%s: ref=%q compiled=%q want %q", c.name, r.RefOutput, r.CompiledOutput, c.wantOut)
		}
		if r.PackagePath == "" || !fileExists(r.PackagePath) {
			t.Errorf("%s: package not written", c.name)
		}
	}
	// The failing-assert case must agree on exit code 1 and stderr class "error".
	last := br.Reports[len(br.Reports)-1]
	if last.RefExit != 1 || last.CompiledExit != 1 || last.RefStderr != "error" || last.CompiledStderr != "error" {
		t.Fatalf("failing case observation: %+v", last)
	}
	// Re-running yields identical digests (deterministic codegen + build).
	br2, _ := ValidateBatch(bin, files, "")
	if br2.BatchSHA256 != br.BatchSHA256 {
		t.Fatal("batch digest is not reproducible")
	}
}

func TestRefutedWhenCompiledOutputDiverges(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	f := write(t, dir, "fib.noe", fibSrc)
	cg, err := codegen.EmitGo(f)
	if err != nil {
		t.Fatal(err)
	}
	pkg := filepath.Join(dir, "never.pkg.json")

	// (1) stdout diverges.
	tampered := strings.Replace(cg.GoSource, "func noeMain() {", "func noeMain() {\n\tnoeOut.WriteString(\"tampered\\n\")", 1)
	rep, err := ValidateGoSource(bin, f, tampered, pkg)
	if err == nil || rep.VerifiedStatus != kernel.StatusRefuted || rep.Equivalent {
		t.Fatalf("stdout divergence must be REFUTED, got %+v err=%v", rep, err)
	}
	if !strings.Contains(rep.Detail, "stdout differs") {
		t.Fatalf("detail = %q", rep.Detail)
	}
	if fileExists(pkg) || rep.Package != nil {
		t.Fatal("no package may be sealed for a refuted translation")
	}

	// (2) exit code diverges.
	exitTampered := strings.Replace(cg.GoSource, "\tnoeMain()\n\treturn 0", "\tnoeMain()\n\treturn 3", 1)
	rep, err = ValidateGoSource(bin, f, exitTampered, "")
	if err == nil || rep.VerifiedStatus != kernel.StatusRefuted || !strings.Contains(rep.Detail, "exit code differs") {
		t.Fatalf("exit divergence must be REFUTED, got %+v err=%v", rep, err)
	}

	// (3) stderr class diverges (compiled prints an error, interpreter does not), same stdout and exit.
	errTampered := strings.Replace(cg.GoSource, "func noeMain() {", "func noeMain() {\n\tos.Stderr.WriteString(\"error[E_X]: boom\\n\")", 1)
	rep, err = ValidateGoSource(bin, f, errTampered, "")
	if err == nil || rep.VerifiedStatus != kernel.StatusRefuted || !strings.Contains(rep.Detail, "stderr class differs") {
		t.Fatalf("stderr divergence must be REFUTED, got %+v err=%v", rep, err)
	}

	// (4) the untampered Go is CHECKED.
	rep, err = ValidateGoSource(bin, f, cg.GoSource, "")
	if err != nil || rep.VerifiedStatus != kernel.StatusChecked {
		t.Fatalf("untampered Go must be CHECKED, got %+v err=%v", rep, err)
	}
}

func TestBatchMixedVerdicts(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	ok := write(t, dir, "ok.noe", "println(1 + 2)\n")
	// Exact Rat is supported now: 7/2 is CHECKED. The Go backend's int64 range is still loud on overflow
	// (the interpreter has big ints): an honest REFUTED for this program, not a silent wrong answer.
	rat := write(t, dir, "rat.noe", "fn p(n: Int) -> Int { if n == 0 { 1 } else { 2 * p(n - 1) } }\nprintln(p(70))\n")
	// Outside the supported subset: codegen refuses, status is UNKNOWN (not REFUTED, not CHECKED).
	lam := write(t, dir, "lambda.noe", "sym x\nprintln(x)\n")

	br, err := ValidateBatch(bin, []string{ok, rat, lam}, "")
	if err != nil {
		t.Fatal(err)
	}
	got := []kernel.Status{br.Reports[0].VerifiedStatus, br.Reports[1].VerifiedStatus, br.Reports[2].VerifiedStatus}
	want := []kernel.Status{kernel.StatusChecked, kernel.StatusRefuted, kernel.StatusUnknown}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("case %d: got %s want %s (%s)", i, got[i], want[i], br.Reports[i].Detail)
		}
	}
	if br.OverallStatus != kernel.StatusRefuted || br.Checked != 1 || br.Refuted != 1 || br.Unknown != 1 {
		t.Fatalf("aggregate = %+v", br)
	}
	// Without the refuted case the aggregate is UNKNOWN; with only good cases it is CHECKED.
	br2, _ := ValidateBatch(bin, []string{ok, lam}, "")
	if br2.OverallStatus != kernel.StatusUnknown {
		t.Fatalf("ok+unsupported overall = %s, want UNKNOWN", br2.OverallStatus)
	}
	br3, _ := ValidateBatch(bin, []string{ok}, "")
	if br3.OverallStatus != kernel.StatusChecked {
		t.Fatalf("ok overall = %s, want CHECKED", br3.OverallStatus)
	}
	br4, _ := ValidateBatch(bin, nil, "")
	if br4.OverallStatus != kernel.StatusUnknown {
		t.Fatalf("empty batch must be UNKNOWN, got %s", br4.OverallStatus)
	}
}

func TestStderrClass(t *testing.T) {
	cases := []struct{ in, class, code string }{
		{"", "none", ""},
		{"  \n", "none", ""},
		{"error[E_RUNTIME_ASSERT]: assertion failed\n --> x.noe:1:1", "error", "E_RUNTIME_ASSERT"},
		{"panic: something", "error", ""},
		{"warning[W_VC_RUNTIME_GUARD]: guard inserted\n --> x.noe:3:26", "warning", ""},
		{"warning[W_X]: w\nerror[E_Y]: e", "error", "E_Y"},
	}
	for _, c := range cases {
		cl, code := stderrClass(c.in)
		if cl != c.class || code != c.code {
			t.Errorf("stderrClass(%q) = %q,%q want %q,%q", c.in, cl, code, c.class, c.code)
		}
	}
}

func TestValidateMissingFileIsUnknownNotChecked(t *testing.T) {
	rep, err := Validate(noetherBin(t), filepath.Join(t.TempDir(), "nope.noe"), "")
	if err == nil || rep.VerifiedStatus != kernel.StatusUnknown {
		t.Fatalf("got %+v err=%v", rep, err)
	}
}

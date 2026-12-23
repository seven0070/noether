package selfhost

import (
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/codegen"
	"noether/internal/kernel"
)

var (
	repoRoot    string
	noetherBin  string
	compilerNoe string
)

func TestMain(m *testing.M) {
	code := func() int {
		var err error
		if repoRoot, err = filepath.Abs("../.."); err != nil {
			panic(err)
		}
		compilerNoe = filepath.Join(repoRoot, "bootstrap", "selfhost_compiler.noe")
		dir, err := os.MkdirTemp("", "noether-selfhost-test-*")
		if err != nil {
			panic(err)
		}
		defer os.RemoveAll(dir)
		// Build a fresh noether from the current sources so the tests never trust a stale bin/noether.
		noetherBin = filepath.Join(dir, "noether")
		cmd := exec.Command("go", "build", "-o", noetherBin, "./cmd/noether")
		cmd.Dir = repoRoot
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOTOOLCHAIN=local")
		if out, err := cmd.CombinedOutput(); err != nil {
			panic("building noether failed: " + err.Error() + "\n" + string(out))
		}
		return m.Run()
	}()
	os.Exit(code)
}

const wantDefaultOutput = "0\n1\n1\n2\n3\n5\n8\n13\n21\n34\ncollatz steps for 27:\n111\nlong\n-97\n"

func readCompiler(t *testing.T) string {
	t.Helper()
	b, err := os.ReadFile(compilerNoe)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func withProgram(t *testing.T, program string) string {
	t.Helper()
	src, err := EmbedProgram(readCompiler(t), program)
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(t.TempDir(), "compiler_variant.noe")
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestExtractAndEmbedRoundTrip(t *testing.T) {
	src := readCompiler(t)
	prog, err := ExtractProgram(src)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(prog, "collatz") || !strings.HasSuffix(prog, "\n") {
		t.Fatalf("unexpected embedded program: %q", prog)
	}
	// The readable comment copy must agree with the character codes.
	for _, line := range strings.Split(strings.TrimSuffix(prog, "\n"), "\n") {
		if !strings.Contains(src, "// | "+line+"\n") {
			t.Fatalf("comment copy missing line %q", line)
		}
	}
	// Re-embedding the same program is the identity.
	again, err := EmbedProgram(src, prog)
	if err != nil {
		t.Fatal(err)
	}
	if again != src {
		t.Fatal("EmbedProgram(ExtractProgram(x)) != x (embedded block is not canonical)")
	}
	other, err := EmbedProgram(src, "println(1)\n")
	if err != nil {
		t.Fatal(err)
	}
	if got, _ := ExtractProgram(other); got != "println(1)\n" {
		t.Fatalf("round trip got %q", got)
	}
	if _, err := EmbedProgram(src, "println(\"caf\u00e9\")"); err == nil {
		t.Fatal("expected non-ASCII program to be rejected")
	}
	if _, err := EmbedProgram("no markers", "println(1)"); err == nil {
		t.Fatal("expected missing markers error")
	}
}

func TestReferenceInterpreter(t *testing.T) {
	prog, err := ExtractProgram(readCompiler(t))
	if err != nil {
		t.Fatal(err)
	}
	got, err := ReferenceRun(prog)
	if err != nil {
		t.Fatal(err)
	}
	if got != wantDefaultOutput {
		t.Fatalf("reference output %q, want %q", got, wantDefaultOutput)
	}
	for _, bad := range []struct{ name, src string }{
		{"undeclared", "println(x)"},
		{"div0", "let a = 1\nprintln(a / 0)"},
		{"type", "println(1 + \"a\")"},
		{"redeclare", "let a = 1\nlet a = 2"},
		{"cond", "if 1 { println(1) }"},
	} {
		if _, err := ReferenceRun(bad.src); err == nil {
			t.Errorf("%s: expected error", bad.name)
		}
	}
}

func TestCompilerIsCodegenCHECKED(t *testing.T) {
	r, err := codegen.EmitGo(compilerNoe)
	if err != nil {
		t.Fatal(err)
	}
	if r.CodegenStatus != kernel.StatusChecked {
		t.Fatalf("codegen status %s, want CHECKED", r.CodegenStatus)
	}
}

// The headline test: real Stage-0 -> Stage-1 -> Stage-2 bootstrap of bootstrap/selfhost_compiler.noe.
func TestBootstrapFixedPoint(t *testing.T) {
	res, err := RunBootstrapCheck(noetherBin, compilerNoe)
	if err != nil {
		t.Fatalf("RunBootstrapCheck: %v", err)
	}
	if res.Status != kernel.StatusChecked {
		t.Fatalf("status %s, want CHECKED (never PROVED)", res.Status)
	}
	if !strings.Contains(res.Scope, "not a rewrite") {
		t.Fatalf("scope statement must be honest: %q", res.Scope)
	}
	if res.InterpreterGo != res.Stage1Go || !res.GoBytesEqual {
		t.Fatal("interpreter and Stage-1 Go source differ")
	}
	if !res.FixedPoint || !res.Stage2Matches {
		t.Fatalf("fixed point=%v stage2 matches=%v", res.FixedPoint, res.Stage2Matches)
	}
	if res.Stage2Output != wantDefaultOutput || res.ExpectedOutput != wantDefaultOutput {
		t.Fatalf("stage2 output %q expected %q", res.Stage2Output, res.ExpectedOutput)
	}
	g := res.Stage1Go
	for _, want := range []string{"package main", "func main()", "for (v_i < 10)", "fmt.Println(\"collatz steps for 27:\")"} {
		if !strings.Contains(g, want) {
			t.Errorf("emitted Go missing %q", want)
		}
	}
	if _, err := parser.ParseFile(token.NewFileSet(), "e.go", g, 0); err != nil {
		t.Fatalf("emitted Go does not parse: %v", err)
	}
	if _, err := format.Source([]byte(g)); err != nil {
		t.Fatalf("emitted Go is not gofmt-able: %v", err)
	}
	if len(res.EmittedSHA256) != 64 || len(res.CompilerSHA256) != 64 || len(res.Stage2SHA256) != 64 {
		t.Fatal("missing SHA-256 digests")
	}
	t.Logf("Stage-0 == Stage-1 emitted Go: %d bytes sha256=%s; Stage-2 output sha256=%s; stage1 build=%s stage2 build=%s",
		len(g), res.EmittedSHA256, res.Stage2SHA256, res.Stage1Build, res.Stage2Build)
}

func TestBootstrapVariantPrograms(t *testing.T) {
	cases := []struct{ name, prog, want string }{
		{"gcd_and_primes", `
let a = 1071
let b = 462
while b != 0 {
  let r = a % b
  a = b
  b = r
}
println("gcd")
println(a)
let count = 0
let n = 2
while n < 50 {
  let d = 2
  let prime = true
  while d * d <= n {
    if n % d == 0 { prime = false }
    d = d + 1
  }
  if prime { count = count + 1 }
  n = n + 1
}
println(count)
`, "gcd\n21\n15\n"},
		{"strings_bools_shadowing", `
let s = "ab" + "cd"
println(s)
println(s == "abcd")
let flag = false
let k = 0
while !flag {
  k = k + 3
  if k > 10 || k == 4 { flag = true }
}
println(k)
let x = 5
if x > 1 {
  let x = 7
  println(x * 2)
}
println(x)
println(-(-x) - -3)
`, "abcd\ntrue\n12\n14\n5\n8\n"},
		{"precedence_associativity", `
// left associativity and precedence
println(2 + 3 * 4 - 10 / 3 % 2)
println((2 + 3) * 4)
println(7 - 2 - 1)
println(100 / 10 / 5)
println(1 < 2 && 2 < 3 || false)
println(10 % 4 == 2)
`, "13\n20\n4\n2\ntrue\ntrue\n"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ref, err := ReferenceRun(tc.prog)
			if err != nil || ref != tc.want {
				t.Fatalf("reference interpreter: %q err=%v, want %q", ref, err, tc.want)
			}
			res, err := RunBootstrapCheck(noetherBin, withProgram(t, tc.prog))
			if err != nil {
				t.Fatal(err)
			}
			if res.Stage2Output != tc.want || !res.FixedPoint || !res.GoBytesEqual || res.Status != kernel.StatusChecked {
				t.Fatalf("bad result: %+v", res)
			}
		})
	}
}

func TestCompilerDiagnostics(t *testing.T) {
	cases := []struct{ name, prog, want string }{
		{"undeclared", "println(y)\n", "code=22"},
		{"redeclared_same_scope", "let a = 1\nlet a = 2\n", "code=23"},
		{"out_of_scope_after_block", "if true { let z = 1 }\nprintln(z)\n", "code=22"},
		{"missing_close_brace", "let a = 1\nwhile a < 3 {\n  a = a + 1\n", "code=21"},
		{"dangling_operator", "println(1 +)\n", "code=20"},
		{"stray_else", "else { }\n", "code=20"},
		{"trailing_close_brace", "let a = 1 }\n", "code=24"},
		{"bad_character", "let a = @\n", "code=10"},
		{"unterminated_string", "println(\"abc", "code=11"},
		{"newline_in_string", "println(\"abc\n", "code=13"},
		{"number_too_long", "println(1234567890123456789)\n", "code=12"},
		{"backslash_in_string", "println(\"a\\b\")\n", "code=13"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			out, err := RunInterpreter(noetherBin, withProgram(t, tc.prog))
			if err != nil {
				t.Fatal(err)
			}
			if !strings.HasPrefix(out, ErrorPrefix) || !strings.Contains(out, tc.want) {
				t.Fatalf("got %q, want prefix %q containing %q", out, ErrorPrefix, tc.want)
			}
			if strings.Count(out, "\n") != 1 {
				t.Fatalf("diagnostic must be a single line, got %q", out)
			}
		})
	}
	// A compiler diagnostic fails the bootstrap check with a clear error.
	_, err := RunBootstrapCheck(noetherBin, withProgram(t, "println(y)\n"))
	if err == nil {
		t.Fatal("expected bootstrap check to fail for a program the reference interpreter rejects")
	}
}

// Stage-1 (native) must reproduce interpreter diagnostics byte-for-byte too.
func TestStage1MatchesInterpreterOnDiagnostics(t *testing.T) {
	p := withProgram(t, "let a = 1\nlet a = 2\n")
	want, err := RunInterpreter(noetherBin, p)
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(t.TempDir(), "stage1")
	if _, err := BuildStage1(p, bin); err != nil {
		t.Fatal(err)
	}
	got, err := exec.Command(bin).Output()
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != want || !strings.Contains(want, "code=23") {
		t.Fatalf("stage1 %q vs interpreter %q", got, want)
	}
}

func TestBootstrapFailsClosed(t *testing.T) {
	if _, err := RunBootstrapCheck(noetherBin, filepath.Join(t.TempDir(), "missing.noe")); err == nil {
		t.Fatal("missing compiler file must fail")
	}
	if _, err := RunBootstrapCheck(filepath.Join(t.TempDir(), "no-such-noether"), compilerNoe); err == nil {
		t.Fatal("missing noether binary must fail")
	}
	bad := filepath.Join(t.TempDir(), "bad.noe")
	if err := os.WriteFile(bad, []byte("println(1)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := RunBootstrapCheck(noetherBin, bad); err == nil {
		t.Fatal("file without embedded program must fail")
	}
	if got := firstDiff("abc", "abd"); got != 2 {
		t.Fatalf("firstDiff=%d", got)
	}
}

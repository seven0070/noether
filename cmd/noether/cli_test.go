package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func buildTestCLI(t *testing.T) string {
	t.Helper()
	bin := filepath.Join(t.TempDir(), "noether")
	cmd := exec.Command("go", "build", "-o", bin, ".")
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build failed: %v\n%s", err, out)
	}
	return bin
}

func runCLI(t *testing.T, bin string, args ...string) (int, string, string) {
	t.Helper()
	cmd := exec.Command(bin, args...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	code := 0
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			code = ee.ExitCode()
		} else {
			t.Fatalf("exec %v failed: %v", args, err)
		}
	}
	return code, stdout.String(), stderr.String()
}

func TestFmtSubcommand(t *testing.T) {
	bin := buildTestCLI(t)
	dir := t.TempDir()
	unformatted := filepath.Join(dir, "u.noe")
	orig := "fn  add( a: Int , b: Int )->Int{\na+b\n}\n"
	if err := os.WriteFile(unformatted, []byte(orig), 0o644); err != nil {
		t.Fatal(err)
	}

	// --check reports diff and exits 1
	code, stdout, stderr := runCLI(t, bin, "fmt", "--check", unformatted)
	if code != 1 {
		t.Fatalf("fmt --check dirty: want 1, got %d (stderr=%s)", code, stderr)
	}
	if !strings.Contains(stdout, "--- ") || !strings.Contains(stdout, "+++ ") {
		t.Fatalf("fmt --check missing unified diff header: %q", stdout)
	}

	// --write formats in place
	code, _, stderr = runCLI(t, bin, "fmt", "--write", dir)
	if code != 0 {
		t.Fatalf("fmt --write: want 0, got %d (stderr=%s)", code, stderr)
	}

	// --check now clean (exit 0)
	code, stdout, stderr = runCLI(t, bin, "fmt", "--check", unformatted)
	if code != 0 {
		t.Fatalf("fmt --check clean: want 0, got %d (stdout=%s stderr=%s)", code, stdout, stderr)
	}

	// Syntax error exits 2
	bad := filepath.Join(dir, "bad.noe")
	if err := os.WriteFile(bad, []byte("fn broken(\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, _, _ = runCLI(t, bin, "fmt", "--check", bad)
	if code != 2 {
		t.Fatalf("fmt syntax error: want 2, got %d", code)
	}

	// Conflicting flags exit 2
	code, _, _ = runCLI(t, bin, "fmt", "--check", "--write", unformatted)
	if code != 2 {
		t.Fatalf("fmt --check --write: want 2, got %d", code)
	}
}

func TestDocSubcommand(t *testing.T) {
	bin := buildTestCLI(t)

	// Builtin v1 doc
	code, stdout, stderr := runCLI(t, bin, "doc", "sin")
	if code != 0 || !strings.Contains(stdout, "sin") || !strings.Contains(stdout, "v1") {
		t.Fatalf("doc sin failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}

	// Builtin v2 doc --json
	code, stdout, stderr = runCLI(t, bin, "doc", "--json", "navier_stokes_2d")
	if code != 0 {
		t.Fatalf("doc --json navier_stokes_2d failed: code=%d stderr=%q", code, stderr)
	}
	var entry DocEntry
	if err := json.Unmarshal([]byte(stdout), &entry); err != nil {
		t.Fatalf("invalid doc json: %v\n%s", err, stdout)
	}
	if entry.Name != "navier_stokes_2d" || entry.Version != "v2" {
		t.Fatalf("unexpected doc entry: %+v", entry)
	}

	// File doc with comment extraction
	dir := t.TempDir()
	srcFile := filepath.Join(dir, "sample.noe")
	src := strings.Join([]string{
		"// Area dimension.",
		"dimension Area = L^2;",
		"",
		"// Computes square of x.",
		"pub fn sq(x: Int) -> Int {",
		"  x * x",
		"}",
		"",
		"// Algebraic identity.",
		"theorem sq_zero { 0 * 0 == 0 } by poly;",
		"",
	}, "\n")
	if err := os.WriteFile(srcFile, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	code, stdout, stderr = runCLI(t, bin, "doc", "--json", srcFile)
	if code != 0 {
		t.Fatalf("doc --json file failed: code=%d stderr=%q", code, stderr)
	}
	var resp struct {
		Target  string     `json:"target"`
		Entries []DocEntry `json:"entries"`
	}
	if err := json.Unmarshal([]byte(stdout), &resp); err != nil {
		t.Fatalf("invalid file doc json: %v\n%s", err, stdout)
	}
	if len(resp.Entries) != 3 {
		t.Fatalf("expected 3 doc entries, got %d: %+v", len(resp.Entries), resp.Entries)
	}
	if !strings.Contains(resp.Entries[1].Summary, "Computes square") {
		t.Fatalf("missing doc comment for sq: %+v", resp.Entries[1])
	}

	// Missing target exits 1
	code, _, _ = runCLI(t, bin, "doc", "nonexistent_builtin_xyz")
	if code != 1 {
		t.Fatalf("doc missing: want 1, got %d", code)
	}

	// Usage error exits 2
	code, _, _ = runCLI(t, bin, "doc")
	if code != 2 {
		t.Fatalf("doc no args: want 2, got %d", code)
	}
}

func TestEngineFlagValidation(t *testing.T) {
	bin := buildTestCLI(t)
	dir := t.TempDir()
	f := filepath.Join(dir, "ok.noe")
	if err := os.WriteFile(f, []byte("let x = 1 + 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	cases := [][]string{
		{"run", "--engine=invalid", f},
		{"prove", "--engine=invalid", f},
		{"test", "--engine=invalid", f},
		{"repl", "--engine=invalid"},
		{"bench", "--engine=invalid", f},
		{"bench", "--workers=0", f},
		{"bench", "--workers=abc", f},
	}
	for _, args := range cases {
		code, _, stderr := runCLI(t, bin, args...)
		if code != 2 {
			t.Errorf("%v: want exit 2, got %d (stderr=%s)", args, code, stderr)
		}
	}
}

func TestBenchSubcommand(t *testing.T) {
	bin := buildTestCLI(t)
	dir := t.TempDir()
	f := filepath.Join(dir, "b.noe")
	src := strings.Join([]string{
		"bench \"sum100\" {",
		"  let mut s = 0",
		"  for i in 0..100 {",
		"    s = s + i",
		"  }",
		"  s",
		"}",
		"",
	}, "\n")
	if err := os.WriteFile(f, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	code, stdout, stderr := runCLI(t, bin, "bench", "--engine=tree", "--runs=2", "--json", f)
	if code != 0 || !json.Valid([]byte(stdout)) {
		t.Fatalf("bench --engine=tree --json failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
	var m map[string]any
	if err := json.Unmarshal([]byte(stdout), &m); err != nil {
		t.Fatal(err)
	}
	for _, key := range []string{"file", "runs", "total_ms", "avg_run_ms", "tree_ms"} {
		if _, ok := m[key]; !ok {
			t.Errorf("bench json missing key %q: %+v", key, m)
		}
	}
}

package repl

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/eval"
	"noether/internal/kernel"
)

func TestREPLCommandsAndMultiline(t *testing.T) {
	certPath := filepath.Join(t.TempDir(), "repl_cert.json")
	input := strings.Join([]string{
		"let x = 40",
		"x + 2",
		"fn double(n) {",
		"  n * 2",
		"}",
		"double(21)",
		":t 3.14",
		":dim 5.0 [m/s]",
		":ast 1 + 2 * 3",
		":fmt fn   f( a , b ){ a+b }",
		":engine",
		":engine bogus",
		"prove (x == 40) by poly",
		":cert",
		":cert " + certPath,
		":help",
		":quit",
		"",
	}, "\n")

	var out bytes.Buffer
	if err := Start(strings.NewReader(input), &out, eval.Options{}); err != nil {
		t.Fatalf("REPL error: %v", err)
	}
	s := out.String()
	for _, want := range []string{
		"42",
		"Rat",
		"L^1 T^-1",
		"fn f(a, b) {",
		"engine: tree",
		"unknown engine",
		"schema: cert/v1",
		"overall_status:",
		"wrote " + certPath,
		"REPL commands:",
		":fmt",
		":engine",
	} {
		if !strings.Contains(s, want) {
			t.Errorf("REPL output missing %q;\nfull output:\n%s", want, s)
		}
	}

	if _, err := os.Stat(certPath); err != nil {
		t.Fatalf("expected cert file written at %s: %v", certPath, err)
	}
	cert, err := kernel.ReadJSON(certPath)
	if err != nil {
		t.Fatalf("ReadJSON failed: %v", err)
	}
	if cert.Schema != kernel.SchemaV1 {
		t.Fatalf("expected v1 schema %q, got %q", kernel.SchemaV1, cert.Schema)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("REPL cert failed kernel.Verify: %v", err)
	}
}

func TestREPLLongLineAndNoTrailingNewline(t *testing.T) {
	longStr := strings.Repeat("a", 70000)
	input := "let s = \"" + longStr + "\"\nlen(s)\n:quit"
	var out bytes.Buffer
	if err := Start(strings.NewReader(input), &out, eval.Options{}); err != nil {
		t.Fatalf("REPL failed on >64KB line: %v", err)
	}
	if !strings.Contains(out.String(), "70000") {
		t.Fatalf("expected length 70000 in REPL output, got tail=%q", out.String()[max(0, out.Len()-120):])
	}
}

func TestREPLEngineValidationAndFmtHistory(t *testing.T) {
	var out bytes.Buffer
	if err := StartWithEngine(strings.NewReader(":quit\n"), &out, eval.Options{}, "invalid"); err == nil {
		t.Fatalf("expected error on unknown engine")
	}

	input := strings.Join([]string{
		"let a=1+2",
		":fmt",
		":engine vm",
		":engine",
		":engine tree",
		":quit",
		"",
	}, "\n")
	out.Reset()
	if err := StartWithEngine(strings.NewReader(input), &out, eval.Options{}, "tree"); err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	s := out.String()
	for _, want := range []string{"let a = 1 + 2", "engine: vm", "engine: tree"} {
		if !strings.Contains(s, want) {
			t.Errorf("REPL output missing %q;\nfull output:\n%s", want, s)
		}
	}
}

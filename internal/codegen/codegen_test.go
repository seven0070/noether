package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestEmitGoAndRunNative(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "hello.noe")
	if err := os.WriteFile(src, []byte("let msg = \"Hello, World!\"\nprintln(msg)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	res, err := EmitGo(src)
	if err != nil {
		t.Fatalf("EmitGo: %v", err)
	}
	goFile := filepath.Join(dir, "main.go")
	if err := os.WriteFile(goFile, []byte(res.GoSource), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("go", "run", goFile).CombinedOutput()
	if err != nil {
		t.Fatalf("go run generated code failed: %v\n%s", err, string(out))
	}
	if strings.TrimSpace(string(out)) != "Hello, World!" {
		t.Fatalf("unexpected output: %q", string(out))
	}
}

func TestEmitGoRecursiveFibAndWASM(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "fib.noe")
	code := "fn fib(n: Int) -> Int {\n  if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }\n}\nprintln(fib(10))\n"
	if err := os.WriteFile(src, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	res, err := EmitGo(src)
	if err != nil {
		t.Fatalf("EmitGo fib: %v", err)
	}
	goFile := filepath.Join(dir, "main.go")
	if err := os.WriteFile(goFile, []byte(res.GoSource), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("go", "run", goFile).CombinedOutput()
	if err != nil {
		t.Fatalf("go run fib failed: %v\n%s", err, string(out))
	}
	if strings.TrimSpace(string(out)) != "55" {
		t.Fatalf("fib(10) = %q, want 55", string(out))
	}
	wasmPath := filepath.Join(dir, "fib.wasm")
	cmd := exec.Command("go", "build", "-o", wasmPath, goFile)
	cmd.Env = append(os.Environ(), "GOOS=js", "GOARCH=wasm", "CGO_ENABLED=0")
	if wout, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("wasm build failed: %v\n%s", err, string(wout))
	}
}

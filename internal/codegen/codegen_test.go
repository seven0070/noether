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

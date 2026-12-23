package codegen

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
)

func goBuild(goSource, outPath string, env []string, extra ...string) error {
	dir, err := os.MkdirTemp("", "noether-gobuild-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	src := filepath.Join(dir, "main.go")
	if err := os.WriteFile(src, []byte(goSource), 0o644); err != nil {
		return err
	}
	abs, err := filepath.Abs(outPath)
	if err != nil {
		return err
	}
	args := append([]string{"build", "-trimpath", "-ldflags=-s -w"}, extra...)
	args = append(args, "-o", abs, src)
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), append([]string{"CGO_ENABLED=0", "GOTOOLCHAIN=local", "GOFLAGS="}, env...)...)
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("go build failed: %v\n%s", err, out)
	}
	return nil
}

// BuildGoBinary compiles generated Go source to a native binary (CGO_ENABLED=0, stdlib only).
func BuildGoBinary(goSource, outPath string) error {
	return goBuild(goSource, outPath, nil)
}

// BuildWASM compiles generated Go source to WebAssembly (GOOS=js GOARCH=wasm, CGO_ENABLED=0).
func BuildWASM(goSource, outPath string) error {
	return goBuild(goSource, outPath, []string{"GOOS=js", "GOARCH=wasm"})
}

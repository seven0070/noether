package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// probeOverlay compiles a synthetic host-writing builtin (probe_write, NOT plot_svg) into a test
// binary through go build -overlay: one file in internal/eval that declares it in the host-effect
// table and registers it, one in internal/types that gives it a signature. Nothing in the repo
// changes. The point is an end-to-end check that the runtime sandbox denial follows the TABLE.
func buildProbeCLI(t *testing.T) string {
	t.Helper()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	evalSrc := `package eval

import (
	"os"

	"noether/internal/value"
)

func init() {
	hostEffects["probe_write"] = HostEffectFSWrite
	extraBuiltinInstallers = append(extraBuiltinInstallers, func(e *Evaluator, reg func(string, value.BuiltinFunc)) {
		reg("probe_write", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
			p := args[0].(value.StringVal).V
			if err := os.WriteFile(p, []byte("written by probe_write"), 0o644); err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.StringVal{V: p}, nil
		})
	})
}
`
	typesSrc := `package types

func init() { BuiltinSigs["probe_write"] = builtinSig{MinArity: 1, MaxArity: 1, Ret: TyString} }
`
	evalFile := filepath.Join(tmp, "zz_probe_eval.go")
	typesFile := filepath.Join(tmp, "zz_probe_types.go")
	for p, s := range map[string]string{evalFile: evalSrc, typesFile: typesSrc} {
		if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	ov, _ := json.Marshal(map[string]map[string]string{"Replace": {
		filepath.Join(root, "internal", "eval", "zz_probe_eval.go"):   evalFile,
		filepath.Join(root, "internal", "types", "zz_probe_types.go"): typesFile,
	}})
	ovFile := filepath.Join(tmp, "overlay.json")
	if err := os.WriteFile(ovFile, ov, 0o644); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(tmp, "noether-probe")
	cmd := exec.Command("go", "build", "-overlay", ovFile, "-o", bin, ".")
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("overlay build failed: %v\n%s", err, out)
	}
	return bin
}

func TestRunSandboxDeniesNonPlotSVGHostWriter(t *testing.T) {
	bin := buildProbeCLI(t)
	dir := t.TempDir()
	target := filepath.Join(dir, "probe_out.txt")
	prog := filepath.Join(dir, "p.noe")
	if err := os.WriteFile(prog, []byte("println(probe_write(\""+filepath.ToSlash(target)+"\"))\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("NOETHER_LEDGER", "off")

	// Control: without --sandbox the probe is a real host writer (the denial below is not vacuous).
	for _, eng := range []string{"vm", "tree"} {
		os.Remove(target)
		code, out, errOut := runCLI(t, bin, "run", "--engine", eng, prog)
		if code != 0 {
			t.Fatalf("%s: unsandboxed probe_write should run, exit %d\n%s%s", eng, code, out, errOut)
		}
		if b, err := os.ReadFile(target); err != nil || string(b) != "written by probe_write" {
			t.Fatalf("%s: probe_write did not write the host file (%v)", eng, err)
		}
	}

	// --sandbox: denied by BOTH engines, nothing written.
	for _, eng := range []string{"vm", "tree"} {
		os.Remove(target)
		code, out, errOut := runCLI(t, bin, "run", "--sandbox", "--engine", eng, prog)
		all := out + errOut
		if code == 0 || !strings.Contains(all, "E_SANDBOX_DENIED") || !strings.Contains(all, "probe_write() is denied in sandbox mode") {
			t.Fatalf("%s: noether run --sandbox must deny probe_write with E_SANDBOX_DENIED, exit %d\n%s", eng, code, all)
		}
		if _, err := os.Stat(target); err == nil {
			t.Fatalf("%s: probe_write wrote %s inside --sandbox", eng, target)
		}
	}
}

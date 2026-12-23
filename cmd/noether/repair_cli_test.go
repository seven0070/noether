package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/sandbox"
)

func repairCLI(t *testing.T, args ...string) (int, string) {
	t.Helper()
	t.Setenv("NOETHER_BIN", buildTestCLI(t))
	t.Setenv("NOETHER_LEDGER", "off")
	old := os.Stdout
	r, w, _ := os.Pipe()
	os.Stdout = w
	code := cmdRepair(args)
	w.Close()
	os.Stdout = old
	buf := make([]byte, 1<<20)
	n, _ := r.Read(buf)
	return code, string(buf[:n])
}

func TestRepairCLIWeakerPolicyFileIsRefused(t *testing.T) {
	if !sandbox.DetectIsolationMode().IsBwrapFS() {
		t.Skip("no sealed sandbox")
	}
	dir := t.TempDir()
	prog := filepath.Join(dir, "p.noe")
	os.WriteFile(prog, []byte("let r: Rat = 0.5f\nprintln(r)\n"), 0o644)
	for name, doc := range map[string]string{
		"unsandboxed": "{\"sandbox\":{\"allowUnsandboxedCommands\":true}}",
		"weaker":      "{\"sandbox\":{\"enableWeakerNestedSandbox\":true}}",
		"excluded":    "{\"sandbox\":{\"excludedCommands\":[\"noether\"]}}",
	} {
		pol := filepath.Join(dir, name+".json")
		os.WriteFile(pol, []byte(doc), 0o644)
		code, _ := repairCLI(t, prog, "--apply", "--policy", pol)
		if code != 3 {
			t.Fatalf("%s: a weaker policy must be refused with exit 3, got %d", name, code)
		}
		if b, _ := os.ReadFile(prog); string(b) != "let r: Rat = 0.5f\nprintln(r)\n" {
			t.Fatalf("%s: file modified", name)
		}
	}
	strict := filepath.Join(dir, "strict.json")
	os.WriteFile(strict, sandbox.StrictPolicy().JSON(), 0o644)
	if code, out := repairCLI(t, prog, "--policy", strict); code != 0 || !strings.Contains(out, "VERIFIED REPAIR") {
		t.Fatalf("the strict policy must be accepted: exit %d\n%s", code, out)
	}
}

func TestRepairCLISuggestIsAdvisoryOnly(t *testing.T) {
	if !sandbox.DetectIsolationMode().IsBwrapFS() {
		t.Skip("no sealed sandbox")
	}
	dir := t.TempDir()
	src := "let s = 0.1f + 0.2f\nprintln(s)\n"
	prog := filepath.Join(dir, "p.noe")
	os.WriteFile(prog, []byte(src), 0o644)
	code, out := repairCLI(t, prog, "--suggest", "--apply")
	if code != 0 || !strings.Contains(out, "SUGGESTIONS (advisory") || !strings.Contains(out, "never applied") || !strings.Contains(out, "abs_rounding_error") {
		t.Fatalf("exit %d, want advisory suggestions with measured metrics:\n%s", code, out)
	}
	if b, _ := os.ReadFile(prog); string(b) != src {
		t.Fatalf("--suggest --apply must never write a suggestion: %q", b)
	}
	// without --suggest there are none
	if _, out := repairCLI(t, prog); strings.Contains(out, "SUGGESTIONS") {
		t.Fatalf("suggestions are opt-in:\n%s", out)
	}
}

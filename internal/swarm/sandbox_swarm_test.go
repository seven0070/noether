package swarm

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/sandbox"
)

func tmpSet(t *testing.T) map[string]bool {
	t.Helper()
	if filepath.Base(os.TempDir()) != "swarm-leak-tmp" {
		d := filepath.Join(t.TempDir(), "swarm-leak-tmp")
		if err := os.MkdirAll(d, 0o755); err == nil {
			t.Setenv("TMPDIR", d)
		}
	}
	m := map[string]bool{}
	for _, pat := range []string{"noether-sbx-*", "noether-swarm-src-*", "noether-swarm-w*", "noether-repair-*"} {
		ms, _ := filepath.Glob(filepath.Join(os.TempDir(), pat))
		for _, p := range ms {
			m[p] = true
		}
	}
	return m
}

func assertNoLeaks(t *testing.T, before map[string]bool) {
	t.Helper()
	for p := range tmpSet(t) {
		if !before[p] {
			t.Errorf("leaked temp sandbox dir: %s", p)
		}
	}
}

// requireNamespaces reports whether this host can run the strict sandbox policy (bwrap with minimal
// rootfs + net + pid isolation). On a weaker host the real-run tests do NOT fall back to the weaker
// mode: they fail (default) or, with NOETHER_ALLOW_WEAK_SANDBOX set, assert that the swarm refuses.
func requireNamespaces(t *testing.T) bool {
	t.Helper()
	if DetectIsolationMode().IsBwrapFS() {
		return true
	}
	if os.Getenv("NOETHER_ALLOW_WEAK_SANDBOX") == "" {
		t.Fatalf("expected real namespace isolation on this box, got %q", DetectIsolationMode())
	}
	rep := RunSandboxed([]string{"../../examples/01_collatz_sieve.noe"}, Options{Workers: 1, NoetherBin: "/bin/true"})
	if rep.Passed != 0 || rep.PolicyDenied != 1 || !rep.Results[0].PolicyDenied {
		t.Fatalf("weak host must be refused, not used: %+v", rep)
	}
	t.Logf("host isolation %q is weaker than the strict policy: swarm refused (no fallback)", DetectIsolationMode())
	return false
}

func TestRunSandboxedSwarmOverRealNoeFiles(t *testing.T) {
	if !requireNamespaces(t) {
		return
	}
	bin, err := FindNoetherBin()
	if err != nil {
		t.Skipf("bin/noether missing: %v", err)
	}
	ex, _ := filepath.Glob("../../examples/*.noe")
	if len(ex) < 8 {
		t.Fatalf("expected many examples, got %d", len(ex))
	}
	targets := append(ex, "../../testdata/fail/01_unit_mismatch_kepler.noe", "../../testdata/fail/04_refinement_unsound.noe")
	before := tmpSet(t)
	rep := RunSandboxed(targets, Options{Workers: 4, NoetherBin: bin})
	t.Logf("mode=%s workers=%d targets=%d passed=%d refuted=%d dur=%.1fms jobs=%v", rep.IsolationMode, rep.Workers, rep.TotalTargets, rep.Passed, rep.Refuted, rep.DurationMS, rep.JobsPerWorker)
	if rep.IsolationMode != DetectIsolationMode() || !rep.IsolationMode.Isolated() {
		t.Fatalf("mode %s", rep.IsolationMode)
	}
	if rep.Policy == nil || !rep.Policy.Enforced || rep.Policy.SHA256 != sandbox.StrictPolicy().Digest() || rep.Policy.AllowUnsandboxedCommands || rep.Policy.EnableWeakerNestedSandbox || rep.Policy.NetworkAllowed {
		t.Fatalf("swarm report must record the enforced strict policy, got %+v", rep.Policy)
	}
	if rep.Passed != len(ex) || rep.Refuted != 2 || !rep.AllCleaned {
		t.Fatalf("unexpected report: passed=%d refuted=%d cleaned=%v", rep.Passed, rep.Refuted, rep.AllCleaned)
	}
	total := 0
	for _, c := range rep.JobsPerWorker {
		total += c
	}
	if total != len(targets) || rep.Workers != 4 {
		t.Fatalf("jobs accounting off: %v", rep.JobsPerWorker)
	}
	dirs := map[string]bool{}
	for _, r := range rep.Results {
		if r.IsolationMode != DetectIsolationMode() || r.DurationMS <= 0 || !r.SandboxCleaned || r.SandboxDir == "" {
			t.Errorf("bad per-worker record: %+v", r)
		}
		if dirs[r.SandboxDir] {
			t.Errorf("shared sandbox dir %s", r.SandboxDir)
		}
		dirs[r.SandboxDir] = true
		if strings.Contains(r.Target, "01_unit_mismatch_kepler") && (r.Passed || len(r.ErrorCodes) == 0 || r.ErrorCodes[0] != "E_DIM_MISMATCH" || r.ExitCode == 0) {
			t.Errorf("kepler must be refuted with E_DIM_MISMATCH: %+v", r)
		}
	}
	assertNoLeaks(t, before)
	// the host files must be untouched (read-only use)
	if _, err := os.Stat("../../examples/01_collatz_sieve.noe"); err != nil {
		t.Fatal(err)
	}
}

func TestRunSandboxedAutoRepairVerifiedInFreshSandbox(t *testing.T) {
	if !requireNamespaces(t) {
		return
	}
	if _, err := FindNoetherBin(); err != nil {
		t.Skip(err)
	}
	before := tmpSet(t)
	rep := RunSandboxed([]string{"../../testdata/fail/01_unit_mismatch_kepler.noe", "../../examples/02_sos_and_quintic_root.noe"}, Options{Workers: 2, AutoRepair: true})
	if rep.Passed != 2 || rep.Refuted != 0 {
		t.Fatalf("auto-repair should yield 2 verified passes: %+v", rep)
	}
	var repaired int
	for _, r := range rep.Results {
		if r.Repaired {
			repaired++
			if r.PatchedSource == "" || r.Strategy == "" {
				t.Errorf("repaired result missing patch: %+v", r)
			}
		}
	}
	if repaired != 1 {
		t.Fatalf("expected exactly 1 repaired, got %d", repaired)
	}
	assertNoLeaks(t, before)
	// original must be untouched
	b, _ := os.ReadFile("../../testdata/fail/01_unit_mismatch_kepler.noe")
	if !strings.Contains(string(b), "0.5 * m * v^2 - G * M / r") {
		t.Fatal("source file was mutated")
	}
}

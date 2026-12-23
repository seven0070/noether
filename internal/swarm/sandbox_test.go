package swarm

import (
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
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

func requireNamespaces(t *testing.T) {
	t.Helper()
	if DetectIsolationMode() != ModeUserNetPidPrlimit && os.Getenv("NOETHER_ALLOW_WEAK_SANDBOX") == "" {
		t.Fatalf("expected real namespace isolation on this box, got %q", DetectIsolationMode())
	}
}

func TestDetectIsolationModeReportsRealNamespaces(t *testing.T) {
	mode := DetectIsolationMode()
	t.Logf("DetectIsolationMode() = %s", mode)
	requireNamespaces(t)
	if mode != ModeUserNetPidPrlimit {
		t.Skipf("weak sandbox allowed: %s", mode)
	}
	if !mode.Isolated() {
		t.Fatal("mode must report isolated")
	}
	// Prove it with a real process: it must be uid 0 (mapped), PID 1 of a fresh pid ns.
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "echo uid=$(id -u) pid=$$"}})
	if r.ExitCode != 0 || !strings.Contains(r.Stdout, "uid=0") || !strings.Contains(r.Stdout, "pid=1") {
		t.Fatalf("not in fresh user+pid namespace: %+v", r)
	}
}

func TestSandboxNetworkIsolation(t *testing.T) {
	requireNamespaces(t)
	before := tmpSet(t)
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "tail -n +3 /proc/net/dev | cut -d: -f1 | tr -d ' '"}})
	ifaces := strings.Fields(r.Stdout)
	if r.ExitCode != 0 || len(ifaces) != 1 || ifaces[0] != "lo" {
		t.Fatalf("sandbox must see only loopback, got %v (%+v)", ifaces, r)
	}
	// Outbound connection must fail inside the sandbox (bash /dev/tcp).
	r = RunInSandbox(SandboxSpec{Argv: []string{"/usr/bin/bash", "-c", "exec 3<>/dev/tcp/1.1.1.1/53"}, Timeout: 10 * time.Second})
	if r.ExitCode == 0 || r.TimedOut {
		t.Fatalf("outbound network must be unreachable in sandbox: %+v", r)
	}
	t.Logf("outbound connect blocked: exit=%d stderr=%q", r.ExitCode, strings.TrimSpace(r.Stderr))
	assertNoLeaks(t, before)
}

func TestSandboxResourceCapsAndTimeout(t *testing.T) {
	requireNamespaces(t)
	before := tmpSet(t)
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "ulimit -v; ulimit -t"}, MemBytes: 1 << 30, CPUSeconds: 7})
	if got := strings.Fields(r.Stdout); len(got) != 2 || got[0] != "1048576" || got[1] != "7" {
		t.Fatalf("prlimit caps not applied: %q (%+v)", r.Stdout, r)
	}
	t0 := time.Now()
	r = RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "sleep 30"}, Timeout: time.Second})
	if !r.TimedOut || time.Since(t0) > 8*time.Second || !r.SandboxCleaned {
		t.Fatalf("timeout not enforced/cleaned: %+v after %s", r, time.Since(t0))
	}
	assertNoLeaks(t, before)
}

func TestSandboxFallbackModeStillCleansUp(t *testing.T) {
	before := tmpSet(t)
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "echo hi > f; cat f"}, ForceMode: ModeTempdirFallback})
	if r.IsolationMode != ModeTempdirFallback || r.ExitCode != 0 || strings.TrimSpace(r.Stdout) != "hi" || !r.SandboxCleaned {
		t.Fatalf("fallback failed: %+v", r)
	}
	assertNoLeaks(t, before)
}

func TestSandboxBwrapModeIfAvailable(t *testing.T) {
	if !fileExec(bwrapBin) || !probe(bwrapArgv(os.TempDir(), "/bin/true")) {
		t.Skip("bwrap unusable on this host")
	}
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "echo ok > f && cat f && ls /proc | head -1 >/dev/null"}, ForceMode: ModeBwrapPrlimit})
	if r.ExitCode != 0 || strings.TrimSpace(r.Stdout) != "ok" || !r.SandboxCleaned {
		t.Fatalf("bwrap mode failed: %+v", r)
	}
}

func TestParallelWorkersShareNoMutableState(t *testing.T) {
	requireNamespaces(t)
	before := tmpSet(t)
	const n = 12
	var wg sync.WaitGroup
	res := make([]SandboxResult, n)
	for i := 0; i < n; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			// Each worker writes a unique marker then lists its cwd: it must see ONLY its own marker.
			res[i] = RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "echo w" + string(rune('a'+i)) + " > marker_" + string(rune('a'+i)) + "; sleep 0.2; ls"}})
		}(i)
	}
	wg.Wait()
	dirs := map[string]bool{}
	for i, r := range res {
		want := "marker_" + string(rune('a'+i))
		if r.ExitCode != 0 || strings.TrimSpace(r.Stdout) != want || !r.SandboxCleaned {
			t.Errorf("worker %d saw foreign state or leaked: %+v", i, r)
		}
		if dirs[r.SandboxDir] {
			t.Errorf("duplicate sandbox dir %s", r.SandboxDir)
		}
		dirs[r.SandboxDir] = true
	}
	assertNoLeaks(t, before)
}

func TestRunSandboxedSwarmOverRealNoeFiles(t *testing.T) {
	requireNamespaces(t)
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
	if rep.IsolationMode != ModeUserNetPidPrlimit {
		t.Fatalf("mode %s", rep.IsolationMode)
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
		if r.IsolationMode != ModeUserNetPidPrlimit || r.DurationMS <= 0 || !r.SandboxCleaned || r.SandboxDir == "" {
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
	requireNamespaces(t)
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

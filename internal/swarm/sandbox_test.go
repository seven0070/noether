package swarm

import (
	"crypto/sha256"
	"encoding/hex"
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
	if DetectIsolationMode() != ModeBwrapFSNetPidPrlimit && os.Getenv("NOETHER_ALLOW_WEAK_SANDBOX") == "" {
		t.Fatalf("expected real namespace isolation on this box, got %q", DetectIsolationMode())
	}
}

func TestDetectIsolationModeReportsBwrapFilesystemIsolation(t *testing.T) {
	mode := DetectIsolationMode()
	t.Logf("DetectIsolationMode() = %s", mode)
	requireNamespaces(t)
	if mode != ModeBwrapFSNetPidPrlimit {
		t.Skipf("weak sandbox allowed: %s", mode)
	}
	if string(mode) != "linux-bwrap-fs-net-pid+prlimit" {
		t.Fatalf("unexpected mode string %q", mode)
	}
	if !mode.Isolated() || !mode.IsBwrapFS() {
		t.Fatal("mode must report isolated bwrap-fs")
	}
	// Prove it with a real process: it must be PID 1/2 of a fresh pid ns (bwrap is init).
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "echo pid=$$; ls /proc | grep -c '^[0-9]'; pwd"}})
	if r.ExitCode != 0 || r.IsolationMode != mode || !strings.Contains(r.Stdout, "pid=2") || !strings.Contains(r.Stdout, "/work") {
		t.Fatalf("not in fresh pid namespace / /work cwd: %+v", r)
	}
}

func TestFallbackUserNetPidModeStillWorks(t *testing.T) {
	if !fileExec(unshareBin) || !probe(unshareArgv("/bin/true")) {
		t.Skip("unshare userns unusable on this host")
	}
	before := tmpSet(t)
	r := RunInSandbox(SandboxSpec{ForceMode: ModeUserNetPidPrlimit, Argv: []string{"/bin/sh", "-c", "echo uid=$(id -u) pid=$$"}})
	if r.ExitCode != 0 || !strings.Contains(r.Stdout, "uid=0") || !strings.Contains(r.Stdout, "pid=1") || !r.SandboxCleaned {
		t.Fatalf("unshare fallback not in fresh user+pid namespace: %+v", r)
	}
	assertNoLeaks(t, before)
}

// canaryDirs returns host directories (that must be invisible in the sandbox) holding a
// freshly written canary file each, with cleanup registered.
func canaryFiles(t *testing.T) map[string]string {
	t.Helper()
	out := map[string]string{}
	var roots []string
	if _, err := os.Stat("/workspace"); err == nil {
		roots = append(roots, "/workspace")
	}
	if h, err := os.UserHomeDir(); err == nil && h != "" {
		roots = append(roots, h)
	}
	for _, root := range roots {
		f, err := os.CreateTemp(root, ".noether-canary-*")
		if err != nil {
			continue
		}
		f.WriteString("TOP-SECRET-CANARY")
		f.Close()
		name := f.Name()
		t.Cleanup(func() { os.Remove(name) })
		out[root] = name
	}
	return out
}

func requireBwrapFS(t *testing.T) {
	t.Helper()
	if DetectIsolationMode() != ModeBwrapFSNetPidPrlimit {
		if os.Getenv("NOETHER_ALLOW_WEAK_SANDBOX") != "" {
			t.Skip("bwrap-fs unavailable; weak sandbox allowed")
		}
		t.Fatalf("expected bwrap filesystem isolation, got %q", DetectIsolationMode())
	}
}

func TestBwrapFSHidesHostFilesystem(t *testing.T) {
	requireBwrapFS(t)
	before := tmpSet(t)
	canaries := canaryFiles(t)
	if len(canaries) == 0 {
		t.Skip("no writable /workspace or HOME to place canaries")
	}
	for root, c := range canaries {
		if _, err := os.Stat(c); err != nil {
			t.Fatal(err)
		}
		r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/cat", c}})
		if r.IsolationMode != ModeBwrapFSNetPidPrlimit || r.ExitCode == 0 || strings.Contains(r.Stdout, "CANARY") ||
			!strings.Contains(r.Stderr, "No such file or directory") {
			t.Errorf("canary under %s readable from sandbox: %+v", root, r)
		}
		t.Logf("read %s -> exit=%d stderr=%q", c, r.ExitCode, strings.TrimSpace(r.Stderr))
		// directory listings of host roots must also fail / be empty
		r = RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "ls " + root + " 2>&1; ls /home /workspace /etc /var /root /mnt /opt/.. 2>&1 | head -30; ls /"}})
		if strings.Contains(r.Stdout, filepath.Base(c)) {
			t.Errorf("sandbox can list host canary: %q", r.Stdout)
		}
		if strings.Contains(r.Stdout, "\nhome\n") || strings.Contains(r.Stdout, "\nworkspace\n") || strings.Contains(r.Stdout, "\netc\n") {
			t.Errorf("host dirs visible at / : %q", r.Stdout)
		}
		t.Logf("sandbox view: %q", strings.Join(strings.Fields(r.Stdout), " "))
	}
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "cat /etc/passwd /etc/shadow 2>&1; test ! -e /etc && echo no-etc; test ! -e /home && test ! -e /workspace && echo no-home-no-workspace"}})
	if !strings.Contains(r.Stdout, "no-etc") || !strings.Contains(r.Stdout, "no-home-no-workspace") || strings.Contains(r.Stdout, "root:") {
		t.Errorf("host /etc, /home or /workspace visible: %+v", r)
	}
	assertNoLeaks(t, before)
}

func TestBwrapFSWritesConfinedToWorkAndTmp(t *testing.T) {
	requireBwrapFS(t)
	before := tmpSet(t)
	hostMarker := "/tmp/noether-fs-marker-" + filepath.Base(t.TempDir())
	script := "for p in /usr/noether_w /usr/bin/noether_w /bin/noether_w /lib/noether_w /etc_w /noether_w /opt/noether_w /opt/noether/bin/noether_w /proc/noether_w /dev/noether_w; do " +
		"if ( : > $p ) 2>/dev/null; then echo WROTE:$p; else echo DENIED:$p; fi; done; " +
		"echo w > /work/ok && echo WORK-OK; echo t > /tmp/ok && echo TMP-OK; echo t > " + hostMarker + " && echo HOSTTMP-WROTE-IN-SANDBOX-ONLY"
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", script}})
	if r.ExitCode != 0 || strings.Contains(r.Stdout, "WROTE:") {
		t.Fatalf("write outside /work,/tmp succeeded: %+v", r)
	}
	if strings.Count(r.Stdout, "DENIED:") != 10 || !strings.Contains(r.Stdout, "WORK-OK") || !strings.Contains(r.Stdout, "TMP-OK") {
		t.Fatalf("unexpected write matrix: %q", r.Stdout)
	}
	// Tmp writes are private to the sandbox's own tmpfs: nothing may appear on the host.
	if _, err := os.Stat(hostMarker); err == nil {
		t.Errorf("sandbox /tmp write leaked onto host: %s", hostMarker)
	}
	if _, err := os.Stat("/usr/noether_w"); err == nil {
		t.Error("write reached host /usr")
	}
	if !r.SandboxCleaned {
		t.Error("workdir not cleaned")
	}
	assertNoLeaks(t, before)
}

func TestBwrapFSNetworkUnreachable(t *testing.T) {
	requireBwrapFS(t)
	r := RunInSandbox(SandboxSpec{Argv: []string{"/usr/bin/bash", "-c", "exec 3<>/dev/tcp/1.1.1.1/53"}, Timeout: 10 * time.Second})
	if r.ExitCode == 0 || r.TimedOut || !strings.Contains(r.Stderr, "Network is unreachable") {
		t.Fatalf("expected 'Network is unreachable': %+v", r)
	}
	t.Logf("outbound blocked: %q", strings.TrimSpace(r.Stderr))
}

func fileSHAForTest(t *testing.T, p string) string {
	t.Helper()
	b, err := os.ReadFile(p)
	if err != nil {
		t.Fatal(err)
	}
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

func TestBwrapFSExposesOnlyWorkerBinaryReadOnly(t *testing.T) {
	requireBwrapFS(t)
	bin, err := FindNoetherBin()
	if err != nil {
		t.Skipf("bin/noether missing: %v", err)
	}
	before := tmpSet(t)
	canaries := canaryFiles(t)
	shaBefore := fileSHAForTest(t, bin)
	// 1. The exposed binary runs inside the sandbox on a file copied into /work (by basename).
	r := RunInSandbox(SandboxSpec{Argv: []string{bin, "check", "--json", "01_collatz_sieve.noe"}, Inputs: []string{"../../examples/01_collatz_sieve.noe"}})
	if r.ExitCode != 0 || !strings.Contains(r.Stdout, "\"ok\"") || r.IsolationMode != ModeBwrapFSNetPidPrlimit {
		t.Fatalf("exposed bin/noether failed in bwrap-fs: %+v", r)
	}
	// 2. It has zero visibility of /workspace or /home, even by absolute path.
	for root, c := range canaries {
		rr := RunInSandbox(SandboxSpec{Argv: []string{bin, "check", "--json", c}})
		if rr.ExitCode == 0 || strings.Contains(rr.Stdout, "CANARY") || strings.Contains(rr.Stderr, "CANARY") {
			t.Errorf("exposed binary saw host canary under %s: %+v", root, rr)
		}
		t.Logf("noether check %s -> exit=%d", c, rr.ExitCode)
	}
	// 3. A sandbox whose Argv[0] is a system path gets NO extra binary mount at all.
	r2 := RunInSandbox(SandboxSpec{Argv: []string{"/bin/sh", "-c", "test ! -e /opt/noether && echo NO-WORKER-BIN"}})
	if !strings.Contains(r2.Stdout, "NO-WORKER-BIN") {
		t.Errorf("worker binary mounted although not in Argv[0]: %+v", r2)
	}
	// 4. The exposed binary runs from /opt/noether/bin and the host copy is untouched.
	r3 := RunInSandbox(SandboxSpec{Argv: []string{bin, "--help"}})
	if !strings.Contains(r3.Stdout+r3.Stderr, "usage: noether") {
		t.Errorf("exposed binary did not run: %+v", r3)
	}
	if got := fileSHAForTest(t, bin); got != shaBefore {
		t.Fatal("host binary was modified from the sandbox")
	}
	assertNoLeaks(t, before)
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
	if rep.IsolationMode != DetectIsolationMode() || !rep.IsolationMode.Isolated() {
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

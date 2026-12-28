package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func captureStdoutForVADEGrowTest(t *testing.T, fn func() int) (int, string) {
	t.Helper()
	origStdout := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stdout = w

	code := fn()

	_ = w.Close()
	os.Stdout = origStdout

	var buf bytes.Buffer
	if _, err := io.Copy(&buf, r); err != nil {
		t.Fatalf("read captured stdout: %v", err)
	}
	_ = r.Close()
	return code, buf.String()
}

func makeTempGrowSubject(t *testing.T) (string, map[string][]byte) {
	t.Helper()
	dir := t.TempDir()
	files := map[string][]byte{
		"subject.json": []byte(`{
  "name": "mini-noether",
  "kind": "harness",
  "stage": "mature",
  "capabilities": ["lean4_proof_search", "covering_synthesis"],
  "limits": ["open conjectures remain OPEN_UNSOLVED"],
  "test_command": ""
}
`),
		"README.md":       []byte("# Mini Noether\n"),
		"main.go":         []byte("package main\n\ntype Solver struct{}\n\nfunc solve() int { return 42 }\n"),
		"main_test.go":    []byte("package main\n\nimport \"testing\"\n\nfunc TestSolve(t *testing.T) {}\n"),
		"thm/sample.lean": []byte("theorem sample_id (n : Nat) : n = n := rfl\n"),
	}
	for rel, content := range files {
		full := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, content, 0o644); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
	return dir, files
}

func TestVADEGrowDemoNoetherCLI(t *testing.T) {
	subjectDir, origFiles := makeTempGrowSubject(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{
			"grow",
			"--demo-noether",
			"--subject=" + subjectDir,
			"--out=" + outDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grow --demo-noether --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.GrowDemoReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal grow demo json: %v\nstdout:\n%s", err, out)
	}
	if rep.FinalForm != "Elder" {
		t.Fatalf("FinalForm = %q, want Elder", rep.FinalForm)
	}
	if !rep.OriginalUntouched {
		t.Fatalf("OriginalUntouched = false, want true")
	}
	if rep.FingerprintBefore == "" || rep.FingerprintBefore != rep.FingerprintAfter {
		t.Fatalf("fingerprint mismatch: before=%q after=%q", rep.FingerprintBefore, rep.FingerprintAfter)
	}
	if len(rep.OpenConjectureStatuses) == 0 {
		t.Fatal("expected non-empty open_conjecture_statuses")
	}
	for k, v := range rep.OpenConjectureStatuses {
		if v != vade.FrontierStatusOpenUnsolved {
			t.Fatalf("open_conjecture_statuses[%q] = %q, want %q", k, v, vade.FrontierStatusOpenUnsolved)
		}
	}
	for _, name := range []string{"state.json", "dashboard.html", "grow_demo_report.json"} {
		if st, err := os.Stat(filepath.Join(outDir, name)); err != nil || st.Size() == 0 {
			t.Fatalf("expected non-empty %s in %s (err=%v)", name, outDir, err)
		}
	}
	for rel, want := range origFiles {
		got, err := os.ReadFile(filepath.Join(subjectDir, rel))
		if err != nil {
			t.Fatalf("read original %s: %v", rel, err)
		}
		if !bytes.Equal(got, want) {
			t.Fatalf("original file %s modified during demo", rel)
		}
	}
}

func TestVADEGrowLifecycleCLI(t *testing.T) {
	subjectDir, origFiles := makeTempGrowSubject(t)
	workDir := t.TempDir()
	statePath := filepath.Join(workDir, "state.json")
	dashPath := filepath.Join(workDir, "custom-dashboard.html")

	// scan
	code, out := captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{"grow", "--action=scan", "--subject=" + subjectDir, "--json"})
	})
	if code != 0 {
		t.Fatalf("grow scan exit=%d, want 0", code)
	}
	var scan vade.GrowScan
	if err := json.Unmarshal([]byte(out), &scan); err != nil {
		t.Fatalf("unmarshal scan json: %v\nstdout:\n%s", err, out)
	}
	if scan.Name != "mini-noether" || scan.Stage != "mature" || scan.GoFuncs < 1 || scan.LeanDecls < 1 {
		t.Fatalf("unexpected scan: %+v", scan)
	}

	// attach
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{
			"grow",
			"--action=attach",
			"--subject=" + subjectDir,
			"--state=" + statePath,
			"--steer=quality:2,reliability:1",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grow attach exit=%d, want 0", code)
	}
	var attached vade.GrowStatus
	if err := json.Unmarshal([]byte(out), &attached); err != nil {
		t.Fatalf("unmarshal attach json: %v\nstdout:\n%s", err, out)
	}
	if attached.Form != "Sprout" || attached.StageAtAttach != "mature" {
		t.Fatalf("unexpected attached status: %+v", attached)
	}

	// observe (grows)
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{
			"grow",
			"--action=observe",
			"--state=" + statePath,
			"--task=prove_sample",
			"--score=0.95",
			"--tags=quality,lean4_proof_search",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grow observe exit=%d, want 0", code)
	}
	var obs vade.GrowObserveReport
	if err := json.Unmarshal([]byte(out), &obs); err != nil {
		t.Fatalf("unmarshal observe json: %v\nstdout:\n%s", err, out)
	}
	if !obs.Grew || obs.Stopped || obs.GrowthPoints <= 0 {
		t.Fatalf("expected growth on observe, got %+v", obs)
	}

	// stop
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{"grow", "--action=stop", "--state=" + statePath, "--json"})
	})
	if code != 0 {
		t.Fatalf("grow stop exit=%d, want 0", code)
	}
	var st vade.GrowStatus
	if err := json.Unmarshal([]byte(out), &st); err != nil {
		t.Fatalf("unmarshal stop json: %v", err)
	}
	if !st.Stopped {
		t.Fatal("expected stopped=true after stop")
	}

	// observe while stopped does not grow
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{
			"grow",
			"--action=observe",
			"--state=" + statePath,
			"--task=blocked_task",
			"--score=0.9",
			"--tags=quality",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grow observe while stopped exit=%d, want 0", code)
	}
	var obsStopped vade.GrowObserveReport
	if err := json.Unmarshal([]byte(out), &obsStopped); err != nil {
		t.Fatalf("unmarshal observe stopped json: %v", err)
	}
	if !obsStopped.Stopped || obsStopped.Grew {
		t.Fatalf("expected stopped=true grew=false, got %+v", obsStopped)
	}

	// resume
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{"grow", "--action=resume", "--state=" + statePath, "--json"})
	})
	if code != 0 {
		t.Fatalf("grow resume exit=%d, want 0", code)
	}
	if err := json.Unmarshal([]byte(out), &st); err != nil {
		t.Fatalf("unmarshal resume json: %v", err)
	}
	if st.Stopped {
		t.Fatal("expected stopped=false after resume")
	}

	// plan (locked at Sprout, returns valid JSON)
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{"grow", "--action=plan", "--state=" + statePath, "--json"})
	})
	if code != 0 {
		t.Fatalf("grow plan exit=%d, want 0", code)
	}
	var plan vade.GrowPlanReport
	if err := json.Unmarshal([]byte(out), &plan); err != nil {
		t.Fatalf("unmarshal plan json: %v\nstdout:\n%s", err, out)
	}
	if plan.Form != "Sprout" || !plan.Locked {
		t.Fatalf("expected planner locked at Sprout, got %+v", plan)
	}

	// dashboard
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{
			"grow",
			"--action=dashboard",
			"--state=" + statePath,
			"--dashboard-out=" + dashPath,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grow dashboard exit=%d, want 0", code)
	}
	dashHTML, err := os.ReadFile(dashPath)
	if err != nil || !strings.Contains(string(dashHTML), "mini-noether") {
		t.Fatalf("expected rendered dashboard containing mini-noether at %s (err=%v)", dashPath, err)
	}

	// detach (keeps grown/ by default, deletes state.json)
	code, out = captureStdoutForVADEGrowTest(t, func() int {
		return cmdVADE([]string{"grow", "--action=detach", "--state=" + statePath, "--json"})
	})
	if code != 0 {
		t.Fatalf("grow detach exit=%d, want 0", code)
	}
	var det vade.GrowDetachReport
	if err := json.Unmarshal([]byte(out), &det); err != nil {
		t.Fatalf("unmarshal detach json: %v\nstdout:\n%s", err, out)
	}
	if !det.Detached || !det.KeptGrown {
		t.Fatalf("unexpected detach report: %+v", det)
	}
	if _, err := os.Stat(statePath); !os.IsNotExist(err) {
		t.Fatalf("expected state file %s removed on detach (err=%v)", statePath, err)
	}
	grownJSONPath := filepath.Join(subjectDir, "grown", "grown.json")
	if st, err := os.Stat(grownJSONPath); err != nil || st.Size() == 0 {
		t.Fatalf("expected non-empty %s after detach (err=%v)", grownJSONPath, err)
	}
	for rel, want := range origFiles {
		got, err := os.ReadFile(filepath.Join(subjectDir, rel))
		if err != nil {
			t.Fatalf("read original %s: %v", rel, err)
		}
		if !bytes.Equal(got, want) {
			t.Fatalf("original file %s modified after detach", rel)
		}
	}
}

func TestVADEGrowInvalidFlagsCLI(t *testing.T) {
	cases := [][]string{
		{"grow"},
		{"grow", "--action=bogus"},
		{"grow", "--action=status"},
		{"grow", "--action=attach"},
		{"grow", "--action=observe"},
		{"grow", "--action=observe", "--state=/tmp/nonexistent-grow-state.json"},
		{"grow", "--action=attach", "--state=/tmp/nonexistent-grow-state.json", "--steer=badentry"},
		{"grow", "--action=run", "--state=/tmp/nonexistent-grow-state.json", "--cycles=0"},
		{"grow", "--action=rollback", "--state=/tmp/nonexistent-grow-state.json"},
		{"grow", "--action=fork", "--state=/tmp/nonexistent-grow-state.json"},
		{"grow", "--action=merge", "--state=/tmp/nonexistent-grow-state.json"},
		{"grow", "--action=teach", "--state=/tmp/nonexistent-grow-state.json"},
	}
	for _, args := range cases {
		if code := cmdVADE(args); code != 2 {
			t.Fatalf("cmdVADE(%v) exit=%d, want 2", args, code)
		}
	}

	origStderr := os.Stderr
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = io.Copy(&buf, r)
	_ = r.Close()
	if code != 0 || !strings.Contains(buf.String(), "grow") {
		t.Fatalf("expected grow in vade help output (code=%d)", code)
	}
}

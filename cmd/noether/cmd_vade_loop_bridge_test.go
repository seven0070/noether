package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func TestVADELoopSyncLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"loop-sync",
			"--subject=" + subjectRoot,
			"--generations=2",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("loop-sync --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.LoopSyncReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal loop-sync json: %v\nstdout:\n%s", err, out)
	}
	if rep.GenerationsRun < 2 {
		t.Fatalf("GenerationsRun=%d, want >= 2", rep.GenerationsRun)
	}
	if rep.RefinedProvedCount < 2 {
		t.Fatalf("RefinedProvedCount=%d, want >= 2", rep.RefinedProvedCount)
	}
	if !rep.GrowOriginalUntouched {
		t.Fatalf("expected GrowOriginalUntouched=true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("expected AllSoundnessGatesPassed=true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatalf("expected OpenConjectureHonesty=true")
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard"} {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("unexpected open conjecture status for %q: %q", k, rep.OpenConjectureStatuses[k])
		}
	}
	if rep.ManifestSHA256 == "" {
		t.Fatalf("expected non-empty ManifestSHA256")
	}
	if _, err := os.Stat(rep.ManifestPath); err != nil {
		t.Fatalf("missing manifest file %q: %v", rep.ManifestPath, err)
	}

	// Verify all 5 Noether Loop interchange files exist and parse cleanly.
	conjecturesPath := filepath.Join(outDir, "conjectures.json")
	conjecturesBytes, err := os.ReadFile(conjecturesPath)
	if err != nil {
		t.Fatalf("read conjectures.json: %v", err)
	}
	var conjectures []vade.LoopConjecture
	if err := json.Unmarshal(conjecturesBytes, &conjectures); err != nil {
		t.Fatalf("parse conjectures.json: %v", err)
	}
	if len(conjectures) == 0 {
		t.Fatalf("expected non-empty conjectures.json")
	}

	libPath := filepath.Join(outDir, "library.jsonl")
	libCount := parseJSONLFileForLoopTest[vade.LoopLibraryRecord](t, libPath)
	if libCount == 0 {
		t.Fatalf("expected non-empty library.jsonl")
	}

	stratPath := filepath.Join(outDir, "strategy_memory.jsonl")
	stratCount := parseJSONLFileForLoopTest[vade.LoopStrategyRecord](t, stratPath)
	if stratCount == 0 {
		t.Fatalf("expected non-empty strategy_memory.jsonl")
	}

	planPath := filepath.Join(outDir, "plan.json")
	planBytes, err := os.ReadFile(planPath)
	if err != nil {
		t.Fatalf("read plan.json: %v", err)
	}
	var plan vade.LoopPlan
	if err := json.Unmarshal(planBytes, &plan); err != nil {
		t.Fatalf("parse plan.json: %v", err)
	}
	if len(plan.Decisions) == 0 || len(plan.Goals) == 0 {
		t.Fatalf("expected non-empty plan decisions (%d) and goals (%d)", len(plan.Decisions), len(plan.Goals))
	}

	growPath := filepath.Join(outDir, "grow_state.json")
	growBytes, err := os.ReadFile(growPath)
	if err != nil {
		t.Fatalf("read grow_state.json: %v", err)
	}
	var growState map[string]any
	if err := json.Unmarshal(growBytes, &growState); err != nil {
		t.Fatalf("parse grow_state.json: %v", err)
	}
	if len(growState) == 0 {
		t.Fatalf("expected non-empty grow_state.json")
	}

	bundle, err := vade.ImportNoetherLoopBundle(outDir)
	if err != nil {
		t.Fatalf("ImportNoetherLoopBundle(%q): %v", outDir, err)
	}
	if len(bundle.Conjectures) != len(conjectures) || len(bundle.Library) != libCount || len(bundle.Strategies) != stratCount || bundle.Plan == nil {
		t.Fatalf("imported bundle mismatch: conj=%d lib=%d strat=%d plan=%v",
			len(bundle.Conjectures), len(bundle.Library), len(bundle.Strategies), bundle.Plan != nil)
	}
}

func parseJSONLFileForLoopTest[T any](t *testing.T, path string) int {
	t.Helper()
	f, err := os.Open(path)
	if err != nil {
		t.Fatalf("open %s: %v", path, err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	count := 0
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var rec T
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			t.Fatalf("parse %s line %d: %v", path, count+1, err)
		}
		count++
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scan %s: %v", path, err)
	}
	return count
}

func TestVADELoopKernelValidationAndHelpCLI(t *testing.T) {
	t.Setenv("NOETHER_LOOP_TOKEN", "")

	// Missing token must be refused with exit 2.
	if code := cmdVADE([]string{"loop-kernel"}); code != 2 {
		t.Fatalf("loop-kernel without token exit=%d, want 2", code)
	}

	// Non-loopback bind without --allow-non-loopback must be refused with exit 2.
	if code := cmdVADE([]string{"loop-kernel", "--addr=0.0.0.0:8766", "--token=test-loop-secret"}); code != 2 {
		t.Fatalf("loop-kernel 0.0.0.0:8766 without --allow-non-loopback exit=%d, want 2", code)
	}

	// Invalid timeout / generations flags must be refused with exit 2.
	if code := cmdVADE([]string{"loop-kernel", "--token=test-loop-secret", "--timeout=0"}); code != 2 {
		t.Fatalf("loop-kernel --timeout=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"loop-sync", "--generations=0"}); code != 2 {
		t.Fatalf("loop-sync --generations=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"loop-sync", "--timeout=0"}); code != 2 {
		t.Fatalf("loop-sync --timeout=0 exit=%d, want 2", code)
	}

	// vade help must list both loop-sync and loop-kernel.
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
	helpOut := buf.String()
	if code != 0 || !strings.Contains(helpOut, "loop-sync") || !strings.Contains(helpOut, "loop-kernel") {
		t.Fatalf("expected loop-sync and loop-kernel in vade help output (code=%d)", code)
	}
}

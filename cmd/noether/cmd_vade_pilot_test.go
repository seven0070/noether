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

func captureStdoutForVADEPilotTest(t *testing.T, fn func() int) (int, string) {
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

func findSubstrateDirForPilotCLITest(t *testing.T) string {
	t.Helper()
	candidates := []string{
		filepath.Join("..", "..", "substrate"),
		"substrate",
	}
	for _, c := range candidates {
		if st, err := os.Stat(c); err == nil && st.IsDir() {
			abs, err := filepath.Abs(c)
			if err == nil {
				return abs
			}
			return c
		}
	}
	t.Fatalf("could not locate substrate directory")
	return ""
}

func TestVADELeanPilotDemoCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADEPilotTest(t, func() int {
		return cmdVADE([]string{
			"lean-pilot",
			"--demo-pilot",
			"--simulate-faults",
			"--workers=3",
			"--lease-ms=150",
			"--lake-dir=" + lakeDir,
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-pilot --demo-pilot --simulate-faults --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.ResearchPilotReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-pilot json: %v\nstdout:\n%s", err, out)
	}

	if !rep.SubstrateSmokePassed {
		t.Fatalf("SubstrateSmokePassed = false, want true")
	}
	if rep.GeneralizationLift <= 0 {
		t.Fatalf("GeneralizationLift = %d, want > 0", rep.GeneralizationLift)
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("AllSoundnessGatesPassed = false, want true")
	}
	if !rep.QueueChainValid {
		t.Fatalf("QueueChainValid = false, want true")
	}
	if !rep.RejectedConceptZeroState {
		t.Fatalf("RejectedConceptZeroState = false, want true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatalf("OpenConjectureHonesty = false, want true")
	}
	if rep.RLVRTrajectoryCount <= 0 || rep.RLVRPositiveRewards <= 0 {
		t.Fatalf("RLVR counts invalid: total=%d positive=%d", rep.RLVRTrajectoryCount, rep.RLVRPositiveRewards)
	}
	if len(rep.GenerationHistory) < 2 || rep.GenerationHistory[1].ReclaimedLeases < 1 || rep.GenerationHistory[1].DuplicateDeliveriesIgnored < 1 {
		t.Fatalf("expected fault injection recovery in Gen 1, got history=%+v", rep.GenerationHistory)
	}
	if _, err := os.Stat(filepath.Join(outDir, "pilot_manifest.json")); err != nil {
		t.Fatalf("expected pilot_manifest.json on disk: %v", err)
	}
	if _, err := os.Stat(filepath.Join(outDir, "pilot_report.md")); err != nil {
		t.Fatalf("expected pilot_report.md on disk: %v", err)
	}
}

func TestVADELeanPilotInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"lean-pilot", "--workers=0"}); code != 2 {
		t.Fatalf("lean-pilot --workers=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-pilot", "--generations=0"}); code != 2 {
		t.Fatalf("lean-pilot --generations=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-pilot", "--max-calls=0"}); code != 2 {
		t.Fatalf("lean-pilot --max-calls=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-pilot", "--lease-ms=0"}); code != 2 {
		t.Fatalf("lean-pilot --lease-ms=0 exit=%d, want 2", code)
	}

	// Verify usage mentions lean-pilot.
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
	if code != 0 || !strings.Contains(buf.String(), "lean-pilot") {
		t.Fatalf("expected lean-pilot in vade help output (code=%d)", code)
	}
}

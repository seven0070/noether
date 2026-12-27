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

func captureStdoutForVADEInventTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanInventDemoCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADEInventTest(t, func() int {
		return cmdVADE([]string{
			"lean-invent",
			"--demo-invent",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-invent --demo-invent --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.ConceptInventionReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-invent json: %v\nstdout:\n%s", err, out)
	}
	if rep.TotalCandidates != 8 {
		t.Fatalf("TotalCandidates = %d, want 8", rep.TotalCandidates)
	}
	if rep.PromotedCount != 2 {
		t.Fatalf("PromotedCount = %d, want 2", rep.PromotedCount)
	}
	if rep.RejectedCount != 6 {
		t.Fatalf("RejectedCount = %d, want 6", rep.RejectedCount)
	}
	if !rep.RejectedLeftZeroGlobalState {
		t.Fatalf("RejectedLeftZeroGlobalState = false, want true")
	}
	if !rep.RegistryChainValid {
		t.Fatalf("RegistryChainValid = false, want true")
	}
	if rep.RegistryEntries != 2 {
		t.Fatalf("RegistryEntries = %d, want 2", rep.RegistryEntries)
	}
	if rep.PromotedHeldOutSolved <= rep.BaselineHeldOutSolved {
		t.Fatalf("expected PromotedHeldOutSolved (%d) > BaselineHeldOutSolved (%d)", rep.PromotedHeldOutSolved, rep.BaselineHeldOutSolved)
	}
	if rep.HeldOutSolvedDelta != rep.PromotedHeldOutSolved-rep.BaselineHeldOutSolved {
		t.Fatalf("HeldOutSolvedDelta = %d, want %d", rep.HeldOutSolvedDelta, rep.PromotedHeldOutSolved-rep.BaselineHeldOutSolved)
	}
	if rep.TotalHeldOutGoals != 6 {
		t.Fatalf("TotalHeldOutGoals = %d, want 6", rep.TotalHeldOutGoals)
	}

	for _, p := range []string{
		filepath.Join(outDir, "concept_registry.jsonl"),
		filepath.Join(outDir, "concept_report.json"),
		filepath.Join(outDir, "concept_report.md"),
	} {
		if info, err := os.Stat(p); err != nil || info.Size() == 0 {
			t.Fatalf("expected non-empty artifact %q on disk (err=%v)", p, err)
		}
	}

	// Verify human-readable table mode also succeeds.
	textDir := t.TempDir()
	codeText, textOut := captureStdoutForVADEInventTest(t, func() int {
		return cmdVADE([]string{
			"lean-invent",
			"--demo-invent",
			"--out=" + textDir,
			"--lean-bin=" + leanBin,
		})
	})
	if codeText != 0 {
		t.Fatalf("lean-invent text mode exit=%d, want 0\nstdout:\n%s", codeText, textOut)
	}
	if !strings.Contains(textOut, "CANDIDATE | KIND | STAGE | PROMOTED") ||
		!strings.Contains(textOut, "Held-Out Lift:") {
		t.Fatalf("expected candidate table and held-out lift summary in text output:\n%s", textOut)
	}
}

func TestVADELeanInventInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"lean-invent", "--min-novelty=1.5"}); code != 2 {
		t.Fatalf("lean-invent --min-novelty=1.5 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-invent", "--max-promoted=0"}); code != 2 {
		t.Fatalf("lean-invent --max-promoted=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-invent", "--max-calls=0"}); code != 2 {
		t.Fatalf("lean-invent --max-calls=0 exit=%d, want 2", code)
	}
}

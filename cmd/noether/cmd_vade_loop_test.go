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

func captureStdoutForVADELoopTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanLoopDemoEvalCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADELoopTest(t, func() int {
		return cmdVADE([]string{
			"lean-loop",
			"--demo-eval",
			"--generations=2",
			"--workers=4",
			"--max-calls=2",
			"--max-nodes=6",
			"--seed=42",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-loop --demo-eval --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.ResearchLoopReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-loop json: %v\nstdout:\n%s", err, out)
	}
	if !rep.SplitAudit.Passed || !rep.SplitAudit.ZeroExactOverlap || !rep.SplitAudit.ZeroSkeletonOverlap {
		t.Fatalf("expected clean SplitAudit, got %+v", rep.SplitAudit)
	}
	if rep.GenerationsRun != 2 || len(rep.History) != 3 {
		t.Fatalf("expected GenerationsRun=2 and 3 history entries, got run=%d hist=%d", rep.GenerationsRun, len(rep.History))
	}
	if rep.KeptGenerations < 1 {
		t.Fatalf("expected KeptGenerations >= 1, got %d", rep.KeptGenerations)
	}
	if !(rep.BestSolved > rep.BaselineSolved || rep.LeanCallsSaved > 0) {
		t.Fatalf("expected equal-compute improvement: baseline_solved=%d best_solved=%d calls_saved=%d",
			rep.BaselineSolved, rep.BestSolved, rep.LeanCallsSaved)
	}
	if !rep.LineageChainValid {
		t.Fatalf("expected LineageChainValid=true")
	}

	// Verify report and lineage files exist on disk and validate.
	reportPath := filepath.Join(outDir, "research_loop_report.json")
	if _, err := os.Stat(reportPath); err != nil {
		t.Fatalf("expected research_loop_report.json on disk: %v", err)
	}
	recs, valid, err := vade.VerifyLoopLineageChain(filepath.Join(outDir, "loop_lineage.jsonl"))
	if err != nil || !valid || len(recs) != 3 {
		t.Fatalf("expected valid 3-record lineage on disk, got valid=%v len=%d err=%v", valid, len(recs), err)
	}

	// Verify human-readable table mode also succeeds.
	textDir := t.TempDir()
	codeText, textOut := captureStdoutForVADELoopTest(t, func() int {
		return cmdVADE([]string{
			"lean-loop",
			"--demo-eval",
			"--generations=1",
			"--workers=4",
			"--max-calls=2",
			"--max-nodes=6",
			"--out=" + textDir,
			"--lean-bin=" + leanBin,
		})
	})
	if codeText != 0 {
		t.Fatalf("lean-loop text mode exit=%d, want 0", codeText)
	}
	if !strings.Contains(textOut, "GEN | DECISION | SOLVED | CALLS | PROOF_B | AUDITOR | AGENDA") ||
		!strings.Contains(textOut, "Equal-Compute Delta:") {
		t.Fatalf("expected ratchet table and delta summary in text output:\n%s", textOut)
	}
}

func TestVADELeanLoopInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"lean-loop", "--generations=0"}); code != 2 {
		t.Fatalf("lean-loop --generations=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-loop", "--workers=0"}); code != 2 {
		t.Fatalf("lean-loop --workers=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-loop", "--max-calls=0"}); code != 2 {
		t.Fatalf("lean-loop --max-calls=0 exit=%d, want 2", code)
	}
}

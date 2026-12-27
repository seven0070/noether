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

func captureStdoutForVADESearchTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanSubstrateCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)

	code, out := captureStdoutForVADESearchTest(t, func() int {
		return cmdVADE([]string{"lean-substrate", "--lean-bin=" + leanBin, "--json"})
	})
	if code != 0 {
		t.Fatalf("lean-substrate --json exit=%d, want 0", code)
	}

	var rep vade.SubstrateAuditReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-substrate json: %v\nstdout:\n%s", err, out)
	}
	if rep.LeanVersion == "" || rep.ToolchainID == "" {
		t.Fatalf("expected non-empty LeanVersion and ToolchainID, got %+v", rep)
	}
	if len(rep.DomainCoverage) < 6 {
		t.Fatalf("expected at least 6 domain coverage rows, got %d", len(rep.DomainCoverage))
	}

	// Verify table output mode also succeeds with exit 0.
	codeTable, tableOut := captureStdoutForVADESearchTest(t, func() int {
		return cmdVADE([]string{"lean-substrate", "--lean-bin=" + leanBin})
	})
	if codeTable != 0 {
		t.Fatalf("lean-substrate table exit=%d, want 0", codeTable)
	}
	if !strings.Contains(tableOut, "DOMAIN") || !strings.Contains(tableOut, "MISSING GAPS") {
		t.Fatalf("expected coverage table headers in output:\n%s", tableOut)
	}
}

func TestVADELeanSearchProvedAndResumeCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()
	rlvrFile := filepath.Join(outDir, "rlvr.jsonl")

	// Run 1: Prove theorem via offline proposer.
	code1, out1 := captureStdoutForVADESearchTest(t, func() int {
		return cmdVADE([]string{
			"lean-search",
			"--name=cli_add_comm",
			"--stmt=∀ a b : Nat, a + b = b + a",
			"--proposer=offline",
			"--workers=2",
			"--max-nodes=12",
			"--max-calls=12",
			"--out=" + outDir,
			"--export-rlvr=" + rlvrFile,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code1 != 0 {
		t.Fatalf("lean-search run 1 exit=%d, want 0", code1)
	}

	var res1 vade.ANDORSearchResult
	if err := json.Unmarshal([]byte(out1), &res1); err != nil {
		t.Fatalf("unmarshal lean-search run 1 json: %v\nstdout:\n%s", err, out1)
	}
	if res1.Outcome == nil || res1.Outcome.EpistemicStatus != "PROVED" || !res1.Outcome.VerifiedByLean {
		t.Fatalf("expected PROVED+VerifiedByLean, got %+v", res1.Outcome)
	}
	if !res1.SoundnessGate.Passed {
		t.Fatalf("expected SoundnessGate.Passed == true, got %+v", res1.SoundnessGate)
	}
	if !res1.TrajectoryValid {
		t.Fatalf("expected valid trajectory hash chain")
	}
	if res1.RLVRExportedRows <= 0 {
		t.Fatalf("expected RLVRExportedRows > 0, got %d", res1.RLVRExportedRows)
	}

	// Run 2: Resume on the same outDir — must hit cache with 0 Lean calls.
	code2, out2 := captureStdoutForVADESearchTest(t, func() int {
		return cmdVADE([]string{
			"lean-search",
			"--name=cli_add_comm",
			"--stmt=∀ a b : Nat, a + b = b + a",
			"--proposer=offline",
			"--workers=2",
			"--out=" + outDir,
			"--resume",
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code2 != 0 {
		t.Fatalf("lean-search resume exit=%d, want 0", code2)
	}

	var res2 vade.ANDORSearchResult
	if err := json.Unmarshal([]byte(out2), &res2); err != nil {
		t.Fatalf("unmarshal lean-search resume json: %v\nstdout:\n%s", err, out2)
	}
	if res2.Outcome == nil || res2.Outcome.EpistemicStatus != "PROVED" {
		t.Fatalf("expected PROVED on resume, got %+v", res2.Outcome)
	}
	if res2.ResumedEntries == 0 || res2.CacheHits == 0 {
		t.Fatalf("expected ResumedEntries > 0 and CacheHits > 0, got resumed=%d cacheHits=%d", res2.ResumedEntries, res2.CacheHits)
	}
	if res2.LeanCalls != 0 {
		t.Fatalf("expected 0 redundant LeanCalls on resumed PROVED, got %d", res2.LeanCalls)
	}
	if !res2.SoundnessGate.Passed {
		t.Fatalf("expected SoundnessGate.Passed == true on resume, got %+v", res2.SoundnessGate)
	}
}

func TestVADELeanSearchRefutedCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADESearchTest(t, func() int {
		return cmdVADE([]string{
			"lean-search",
			"--name=cli_false_succ",
			"--stmt=∀ n : Nat, n + 1 = n",
			"--proposer=offline",
			"--workers=2",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-search refuted exit=%d, want 0", code)
	}

	var res vade.ANDORSearchResult
	if err := json.Unmarshal([]byte(out), &res); err != nil {
		t.Fatalf("unmarshal lean-search refuted json: %v\nstdout:\n%s", err, out)
	}
	if res.Outcome == nil || res.Outcome.EpistemicStatus != "REFUTED" || !res.Outcome.VerifiedByLean {
		t.Fatalf("expected REFUTED+VerifiedByLean, got %+v", res.Outcome)
	}
	if res.CertifiedPrunes != 1 {
		t.Fatalf("expected CertifiedPrunes == 1, got %d", res.CertifiedPrunes)
	}
	if !res.TrajectoryValid {
		t.Fatalf("expected valid trajectory hash chain")
	}
}

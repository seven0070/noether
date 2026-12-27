package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"strings"
	"testing"

	"noether/internal/vade"
)

func captureStdoutForVADELearnTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanLearnListOpen(t *testing.T) {
	code, out := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{"lean-learn", "--list-open", "--json"})
	})
	if code != 0 {
		t.Fatalf("lean-learn --list-open --json exit=%d, want 0", code)
	}

	var probs []vade.OpenProblem
	if err := json.Unmarshal([]byte(out), &probs); err != nil {
		t.Fatalf("unmarshal --list-open json: %v\nstdout:\n%s", err, out)
	}
	if len(probs) != 12 {
		t.Fatalf("expected 12 registered open problems, got %d", len(probs))
	}

	seen := make(map[string]bool, len(probs))
	for _, p := range probs {
		seen[p.ID] = true
		if p.KnownStatus != vade.FrontierStatusOpenUnsolved {
			t.Fatalf("open problem %q KnownStatus = %q, want %q", p.ID, p.KnownStatus, vade.FrontierStatusOpenUnsolved)
		}
	}
	for _, wantID := range []string{
		"collatz", "goldbach", "legendre",
		"twin_primes", "odd_perfect", "brocard",
		"erdos_straus", "beal", "bunyakovsky_sq1",
		"sophie_germain", "mersenne_primes", "fermat_composites",
	} {
		if !seen[wantID] {
			t.Fatalf("missing open problem %q in --list-open output", wantID)
		}
	}

	// Also confirm table output succeeds with exit 0.
	codeTable, tableOut := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{"lean-learn", "--list-open"})
	})
	if codeTable != 0 {
		t.Fatalf("lean-learn --list-open exit=%d, want 0", codeTable)
	}
	if tableOut == "" {
		t.Fatalf("expected non-empty table output from lean-learn --list-open")
	}
}

func assertVADELearnTaxonomyCLI(t *testing.T, rep vade.FrontierLearnReport) {
	t.Helper()
	sum := rep.InvariantCount + rep.CongruenceDescentCount + rep.BoundedCheckCount
	if sum != rep.TotalLearnedTheorems {
		t.Fatalf("%s taxonomy sum inv(%d)+desc(%d)+bound(%d)=%d != TotalLearnedTheorems(%d)",
			rep.TargetID, rep.InvariantCount, rep.CongruenceDescentCount, rep.BoundedCheckCount, sum, rep.TotalLearnedTheorems)
	}
	wantArtifacts := rep.TotalLearnedTheorems + rep.TotalRefutedHypotheses
	if rep.TotalVerifiedArtifacts != wantArtifacts {
		t.Fatalf("%s TotalVerifiedArtifacts=%d != learned(%d)+refuted(%d)=%d",
			rep.TargetID, rep.TotalVerifiedArtifacts, rep.TotalLearnedTheorems, rep.TotalRefutedHypotheses, wantArtifacts)
	}
}

func TestVADELeanLearnCollatzCrossRunPersistence(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	// Run 1: Round 1
	code1, out1 := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{
			"lean-learn",
			"--target=collatz",
			"--rounds=1",
			"--max-mod-bits=6",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--workers=2",
			"--json",
		})
	})
	if code1 != 0 {
		t.Fatalf("lean-learn run 1 exit=%d, want 0", code1)
	}

	var rep1 vade.FrontierLearnReport
	if err := json.Unmarshal([]byte(out1), &rep1); err != nil {
		t.Fatalf("unmarshal run 1 report: %v\nstdout:\n%s", err, out1)
	}
	if rep1.TargetStatus != vade.FrontierStatusOpenUnsolved {
		t.Fatalf("run 1 TargetStatus = %q, want %q", rep1.TargetStatus, vade.FrontierStatusOpenUnsolved)
	}
	if rep1.RoundsCompleted != 1 {
		t.Fatalf("run 1 RoundsCompleted = %d, want 1", rep1.RoundsCompleted)
	}
	if rep1.TotalLearnedTheorems <= 0 {
		t.Fatalf("run 1 TotalLearnedTheorems = %d, want > 0", rep1.TotalLearnedTheorems)
	}
	if rep1.ReusedFromMemoryCount != 0 {
		t.Fatalf("run 1 ReusedFromMemoryCount = %d, want 0", rep1.ReusedFromMemoryCount)
	}
	assertVADELearnTaxonomyCLI(t, rep1)
	if rep1.DensityPct <= 0 {
		t.Fatalf("run 1 DensityPct = %.4f, want > 0", rep1.DensityPct)
	}
	if !rep1.MemoryChainValid {
		t.Fatalf("run 1 MemoryChainValid = false, want true")
	}

	// Run 2: Round 2 continuing from the same --out directory
	code2, out2 := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{
			"lean-learn",
			"--target=collatz",
			"--rounds=1",
			"--max-mod-bits=6",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--workers=2",
			"--json",
		})
	})
	if code2 != 0 {
		t.Fatalf("lean-learn run 2 exit=%d, want 0", code2)
	}

	var rep2 vade.FrontierLearnReport
	if err := json.Unmarshal([]byte(out2), &rep2); err != nil {
		t.Fatalf("unmarshal run 2 report: %v\nstdout:\n%s", err, out2)
	}
	if rep2.TargetStatus != vade.FrontierStatusOpenUnsolved {
		t.Fatalf("run 2 TargetStatus = %q, want %q", rep2.TargetStatus, vade.FrontierStatusOpenUnsolved)
	}
	if rep2.RoundsCompleted != 2 {
		t.Fatalf("run 2 RoundsCompleted = %d, want 2", rep2.RoundsCompleted)
	}
	if rep2.ReusedFromMemoryCount <= 0 || rep2.ReusedFromMemoryCount != rep1.TotalVerifiedArtifacts {
		t.Fatalf("run 2 ReusedFromMemoryCount = %d, want %d (> 0)", rep2.ReusedFromMemoryCount, rep1.TotalVerifiedArtifacts)
	}
	assertVADELearnTaxonomyCLI(t, rep2)
	if rep2.TotalLearnedTheorems <= rep1.TotalLearnedTheorems {
		t.Fatalf("run 2 TotalLearnedTheorems (%d) did not strictly grow over run 1 (%d)",
			rep2.TotalLearnedTheorems, rep1.TotalLearnedTheorems)
	}
	if rep2.DensityPct <= rep1.DensityPct {
		t.Fatalf("run 2 DensityPct (%.4f%%) did not strictly grow over run 1 (%.4f%%)",
			rep2.DensityPct, rep1.DensityPct)
	}
	if !rep2.MemoryChainValid {
		t.Fatalf("run 2 MemoryChainValid = false, want true")
	}
}

func TestVADELeanLearnBrocardCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{
			"lean-learn",
			"--target=brocard",
			"--rounds=1",
			"--max-mod-bits=6",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--workers=2",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-learn --target=brocard exit=%d, want 0", code)
	}

	var rep vade.FrontierLearnReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal brocard report: %v\nstdout:\n%s", err, out)
	}
	if rep.TargetID != "brocard" {
		t.Fatalf("TargetID = %q, want %q", rep.TargetID, "brocard")
	}
	if rep.TargetStatus != vade.FrontierStatusOpenUnsolved {
		t.Fatalf("TargetStatus = %q, want %q", rep.TargetStatus, vade.FrontierStatusOpenUnsolved)
	}
	if rep.RoundsCompleted != 1 {
		t.Fatalf("RoundsCompleted = %d, want 1", rep.RoundsCompleted)
	}
	if rep.TotalLearnedTheorems <= 0 {
		t.Fatalf("TotalLearnedTheorems = %d, want > 0", rep.TotalLearnedTheorems)
	}
	if rep.TotalRefutedHypotheses <= 0 {
		t.Fatalf("TotalRefutedHypotheses = %d, want > 0", rep.TotalRefutedHypotheses)
	}
	if !rep.MemoryChainValid {
		t.Fatalf("MemoryChainValid = false, want true")
	}
	assertVADELearnTaxonomyCLI(t, rep)
}

func TestVADELeanLearnErdosStrausCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{
			"lean-learn",
			"--target=erdos_straus",
			"--rounds=2",
			"--max-mod-bits=6",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--workers=2",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-learn --target=erdos_straus exit=%d, want 0", code)
	}

	var rep vade.FrontierLearnReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal erdos_straus report: %v\nstdout:\n%s", err, out)
	}
	if rep.TargetID != "erdos_straus" {
		t.Fatalf("TargetID = %q, want %q", rep.TargetID, "erdos_straus")
	}
	if rep.TargetStatus != vade.FrontierStatusOpenUnsolved {
		t.Fatalf("TargetStatus = %q, want %q", rep.TargetStatus, vade.FrontierStatusOpenUnsolved)
	}
	if rep.RoundsCompleted != 2 {
		t.Fatalf("RoundsCompleted = %d, want 2", rep.RoundsCompleted)
	}
	if rep.DensityPct <= 90.0 {
		t.Fatalf("DensityPct = %.4f%% (%d/%d), want > 90%%", rep.DensityPct, rep.DensityNum, rep.DensityDen)
	}
	if len(rep.PathStats) == 0 || rep.RecommendedNextPath != "congruence_descent" || rep.PathSelectionReason == "" {
		t.Fatalf("adaptive path unexpected: len=%d rec=%q reason=%q",
			len(rep.PathStats), rep.RecommendedNextPath, rep.PathSelectionReason)
	}
	if !rep.MemoryChainValid {
		t.Fatalf("MemoryChainValid = false, want true")
	}
	assertVADELearnTaxonomyCLI(t, rep)
}

func TestVADELeanLearnFermatCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADELearnTest(t, func() int {
		return cmdVADE([]string{
			"lean-learn",
			"--target=fermat_composites",
			"--rounds=1",
			"--max-mod-bits=6",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--workers=2",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-learn --target=fermat_composites exit=%d, want 0", code)
	}

	var rep vade.FrontierLearnReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal fermat_composites report: %v\nstdout:\n%s", err, out)
	}
	if rep.TargetID != "fermat_composites" {
		t.Fatalf("TargetID = %q, want %q", rep.TargetID, "fermat_composites")
	}
	if rep.TargetStatus != vade.FrontierStatusOpenUnsolved {
		t.Fatalf("TargetStatus = %q, want %q", rep.TargetStatus, vade.FrontierStatusOpenUnsolved)
	}
	if rep.RoundsCompleted != 1 {
		t.Fatalf("RoundsCompleted = %d, want 1", rep.RoundsCompleted)
	}
	if rep.TotalLearnedTheorems <= 0 {
		t.Fatalf("TotalLearnedTheorems = %d, want > 0", rep.TotalLearnedTheorems)
	}
	if rep.TotalRefutedHypotheses <= 0 {
		t.Fatalf("TotalRefutedHypotheses = %d, want > 0", rep.TotalRefutedHypotheses)
	}
	if !rep.MemoryChainValid {
		t.Fatalf("MemoryChainValid = false, want true")
	}
	assertVADELearnTaxonomyCLI(t, rep)

	mem, err := vade.LoadFrontierMemory(rep.MemoryFile)
	if err != nil {
		t.Fatalf("LoadFrontierMemory(fermat_composites): %v", err)
	}
	foundF5Composite := false
	forbidden := []string{"sorryAx", "ofReduceBool", "trustCompiler", "admit"}
	for _, e := range mem.Entries {
		if e.RecordType == vade.FrontierRecordRoundSnapshot {
			continue
		}
		if !e.VerifiedByLean || strings.TrimSpace(e.Axioms) == "" {
			t.Fatalf("entry %s missing Lean verification or axioms", e.Name)
		}
		for _, bad := range forbidden {
			if strings.Contains(e.Axioms, bad) {
				t.Fatalf("entry %s contains forbidden axiom %q in %q", e.Name, bad, e.Axioms)
			}
		}
		if e.RecordType == vade.FrontierRecordLearnedTheorem &&
			strings.Contains(e.Statement, "2 ^ (2 ^ 5) + 1") &&
			strings.Contains(e.Statement, "¬") &&
			strings.Contains(e.Statement, "isPrime") {
			foundF5Composite = true
		}
	}
	if !foundF5Composite {
		t.Fatalf("expected Lean-verified theorem proving F_5 (2 ^ (2 ^ 5) + 1) is composite in %s", rep.MemoryFile)
	}
}

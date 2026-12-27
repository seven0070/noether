package vade

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func flTestLeanBin(t *testing.T) string {
	t.Helper()
	bin, err := flResolveLeanBin("")
	if err != nil {
		t.Skipf("lean binary unavailable: %v", err)
	}
	return bin
}

func flAssertCleanAxioms(t *testing.T, mem *FrontierMemory) {
	t.Helper()
	forbidden := []string{"sorryAx", "ofReduceBool", "trustCompiler", "admit"}
	for _, e := range mem.Entries {
		if e.RecordType == FrontierRecordRoundSnapshot {
			continue
		}
		if !e.VerifiedByLean {
			t.Fatalf("persisted entry %s (%s) is not VerifiedByLean", e.Name, e.RecordType)
		}
		if strings.TrimSpace(e.Axioms) == "" {
			t.Fatalf("persisted entry %s (%s) has empty Axioms", e.Name, e.RecordType)
		}
		for _, bad := range forbidden {
			if strings.Contains(e.Axioms, bad) {
				t.Fatalf("persisted entry %s has forbidden axiom token %q in %q", e.Name, bad, e.Axioms)
			}
		}
	}
}

func TestFrontierLearnerComputeProvedDensity(t *testing.T) {
	num, den, pct := ComputeProvedDensity(nil)
	if num != 0 || den != 1 || pct != 0 {
		t.Fatalf("empty density = %d/%d (%.4f%%), want 0/1 (0%%)", num, den, pct)
	}

	num, den, pct = ComputeProvedDensity([]FrontierCongruenceClass{
		{Modulus: 2, Residue: 0},
	})
	if num != 1 || den != 2 || pct != 50.0 {
		t.Fatalf("mod 2 density = %d/%d (%.4f%%), want 1/2 (50%%)", num, den, pct)
	}

	// Overlapping classes (0 mod 2, 2 mod 4, 0 mod 8) must NOT be double-counted.
	num, den, pct = ComputeProvedDensity([]FrontierCongruenceClass{
		{Modulus: 2, Residue: 0},
		{Modulus: 4, Residue: 2},
		{Modulus: 8, Residue: 0},
		{Modulus: 4, Residue: 1},
	})
	if num != 3 || den != 4 || pct != 75.0 {
		t.Fatalf("overlapping density = %d/%d (%.4f%%), want 3/4 (75%%)", num, den, pct)
	}

	// Adding 3 mod 16 to {0 mod 2, 1 mod 4} adds 1/16 -> 13/16 = 81.25%.
	num, den, pct = ComputeProvedDensity([]FrontierCongruenceClass{
		{Modulus: 2, Residue: 0},
		{Modulus: 4, Residue: 1},
		{Modulus: 16, Residue: 3},
	})
	if num != 13 || den != 16 || pct != 81.25 {
		t.Fatalf("terras mod 16 density = %d/%d (%.4f%%), want 13/16 (81.25%%)", num, den, pct)
	}
}

func TestFrontierLearnerMemoryTamperDetection(t *testing.T) {
	dir := t.TempDir()
	memPath := filepath.Join(dir, flMemoryFilename)

	store, err := OpenFrontierMemoryStore(memPath)
	if err != nil {
		t.Fatalf("OpenFrontierMemoryStore: %v", err)
	}

	if _, err := store.Append(FrontierMemoryEntry{
		RecordType:     FrontierRecordLearnedTheorem,
		TargetID:       "collatz",
		Name:           "thm_one",
		Kind:           "congruence_descent",
		Round:          1,
		Statement:      "∀ k : Nat, k = k",
		ProofBody:      "intro k; rfl",
		Axioms:         "'thm_one' does not depend on any axioms",
		Modulus:        2,
		Residue:        0,
		Steps:          1,
		VerifiedByLean: true,
	}); err != nil {
		t.Fatalf("Append entry 1: %v", err)
	}

	if _, err := store.Append(FrontierMemoryEntry{
		RecordType:     FrontierRecordRefutedHypothesis,
		TargetID:       "collatz",
		Name:           "probe_one",
		Kind:           "false_probe",
		Round:          1,
		Statement:      "∀ n : Nat, n = 0",
		ProofBody:      "intro h; have := h 1; omega",
		Axioms:         "'probe_one' does not depend on any axioms",
		VerifiedByLean: true,
	}); err != nil {
		t.Fatalf("Append entry 2: %v", err)
	}

	loaded, err := LoadFrontierMemory(memPath)
	if err != nil {
		t.Fatalf("LoadFrontierMemory valid file: %v", err)
	}
	if !loaded.ChainValid || len(loaded.Entries) != 2 || len(loaded.LearnedByName) != 1 || len(loaded.RefutedByName) != 1 {
		t.Fatalf("unexpected loaded memory state: valid=%v entries=%d learned=%d refuted=%d",
			loaded.ChainValid, len(loaded.Entries), len(loaded.LearnedByName), len(loaded.RefutedByName))
	}

	// Tamper 1 byte in the statement of entry 1 and verify rejection.
	raw, err := os.ReadFile(memPath)
	if err != nil {
		t.Fatalf("ReadFile: %v", err)
	}
	tampered := strings.Replace(string(raw), "thm_one", "thm_onf", 1)
	if tampered == string(raw) {
		t.Fatalf("failed to mutate memory file for tamper test")
	}
	if err := os.WriteFile(memPath, []byte(tampered), 0o644); err != nil {
		t.Fatalf("WriteFile tampered: %v", err)
	}

	if _, err := LoadFrontierMemory(memPath); err == nil {
		t.Fatalf("LoadFrontierMemory accepted 1-byte tampered frontier_memory.jsonl")
	}
}

func flAssertTaxonomy(t *testing.T, rep *FrontierLearnReport) {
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

func TestFrontierLearnerCollatzMultiRoundPersistence(t *testing.T) {
	leanBin := flTestLeanBin(t)
	outDir := t.TempDir()

	// Round 1
	cfg1 := FrontierLearnConfig{
		TargetID:           "collatz",
		Rounds:             1,
		MaxModBits:         6,
		OutDir:             outDir,
		LeanBin:            leanBin,
		Workers:            2,
		AttemptTargetFirst: true,
	}
	rep1, err := RunFrontierLearning(context.Background(), cfg1)
	if err != nil {
		t.Fatalf("RunFrontierLearning Round 1 failed: %v", err)
	}
	if rep1.TargetStatus != FrontierStatusOpenUnsolved {
		t.Fatalf("Round 1 TargetStatus = %q, want %q", rep1.TargetStatus, FrontierStatusOpenUnsolved)
	}
	if rep1.RoundsCompleted != 1 {
		t.Fatalf("Round 1 RoundsCompleted = %d, want 1", rep1.RoundsCompleted)
	}
	if rep1.TotalLearnedTheorems <= 0 {
		t.Fatalf("Round 1 TotalLearnedTheorems = %d, want > 0", rep1.TotalLearnedTheorems)
	}
	if rep1.TotalRefutedHypotheses <= 0 {
		t.Fatalf("Round 1 TotalRefutedHypotheses = %d, want > 0", rep1.TotalRefutedHypotheses)
	}
	if rep1.ReusedFromMemoryCount != 0 {
		t.Fatalf("Round 1 ReusedFromMemoryCount = %d, want 0", rep1.ReusedFromMemoryCount)
	}
	flAssertTaxonomy(t, rep1)
	if rep1.DensityPct <= 0 || rep1.DensityNum == 0 || rep1.DensityDen == 0 {
		t.Fatalf("Round 1 density = %d/%d (%.4f%%), want > 0", rep1.DensityNum, rep1.DensityDen, rep1.DensityPct)
	}
	if !rep1.MemoryChainValid {
		t.Fatalf("Round 1 MemoryChainValid = false, want true")
	}

	mem1, err := LoadFrontierMemory(rep1.MemoryFile)
	if err != nil {
		t.Fatalf("LoadFrontierMemory after Round 1: %v", err)
	}
	flAssertCleanAxioms(t, mem1)

	// Confirm frontier_report.json was written and is valid JSON.
	repBytes, err := os.ReadFile(filepath.Join(outDir, flReportFilename))
	if err != nil {
		t.Fatalf("read frontier_report.json: %v", err)
	}
	var decodedRep FrontierLearnReport
	if err := json.Unmarshal(repBytes, &decodedRep); err != nil {
		t.Fatalf("unmarshal frontier_report.json: %v", err)
	}
	if decodedRep.TargetStatus != FrontierStatusOpenUnsolved {
		t.Fatalf("decoded report TargetStatus = %q, want %q", decodedRep.TargetStatus, FrontierStatusOpenUnsolved)
	}
	flAssertTaxonomy(t, &decodedRep)

	// Round 2 against the SAME OutDir: must reload Round 1 without re-proving and strictly increase progress.
	cfg2 := cfg1
	rep2, err := RunFrontierLearning(context.Background(), cfg2)
	if err != nil {
		t.Fatalf("RunFrontierLearning Round 2 failed: %v", err)
	}
	if rep2.TargetStatus != FrontierStatusOpenUnsolved {
		t.Fatalf("Round 2 TargetStatus = %q, want %q", rep2.TargetStatus, FrontierStatusOpenUnsolved)
	}
	if !rep2.MemoryChainValid {
		t.Fatalf("Round 2 MemoryChainValid = false, want true")
	}
	if rep2.RoundsCompleted != 2 {
		t.Fatalf("Round 2 RoundsCompleted = %d, want 2", rep2.RoundsCompleted)
	}
	if rep2.ReusedFromMemoryCount <= 0 || rep2.ReusedFromMemoryCount != rep1.TotalVerifiedArtifacts {
		t.Fatalf("Round 2 ReusedFromMemoryCount = %d, want %d (> 0)", rep2.ReusedFromMemoryCount, rep1.TotalVerifiedArtifacts)
	}
	flAssertTaxonomy(t, rep2)
	if rep2.TotalLearnedTheorems <= rep1.TotalLearnedTheorems {
		t.Fatalf("Round 2 TotalLearnedTheorems (%d) did not strictly increase over Round 1 (%d)",
			rep2.TotalLearnedTheorems, rep1.TotalLearnedTheorems)
	}
	if rep2.DensityPct <= rep1.DensityPct {
		t.Fatalf("Round 2 DensityPct (%.4f%%, %d/%d) did not strictly increase over Round 1 (%.4f%%, %d/%d)",
			rep2.DensityPct, rep2.DensityNum, rep2.DensityDen, rep1.DensityPct, rep1.DensityNum, rep1.DensityDen)
	}

	mem2, err := LoadFrontierMemory(rep2.MemoryFile)
	if err != nil {
		t.Fatalf("LoadFrontierMemory after Round 2: %v", err)
	}
	flAssertCleanAxioms(t, mem2)

	// Verify zero duplicate re-proving of Round 1 items in frontier_memory.jsonl.
	seen := make(map[string]int, len(mem2.Entries))
	for _, e := range mem2.Entries {
		if e.RecordType == FrontierRecordRoundSnapshot {
			continue
		}
		key := e.RecordType + ":" + e.Name
		seen[key]++
		if seen[key] > 1 {
			t.Fatalf("duplicate persisted entry %q found across rounds (count=%d)", key, seen[key])
		}
	}
}

func TestFrontierLearnerGoldbachAndLegendreSmoke(t *testing.T) {
	leanBin := flTestLeanBin(t)

	for _, targetID := range []string{"goldbach", "legendre"} {
		t.Run(targetID, func(t *testing.T) {
			outDir := t.TempDir()
			cfg := FrontierLearnConfig{
				TargetID:           targetID,
				Rounds:             1,
				MaxModBits:         6,
				OutDir:             outDir,
				LeanBin:            leanBin,
				Workers:            2,
				AttemptTargetFirst: true,
			}
			rep, err := RunFrontierLearning(context.Background(), cfg)
			if err != nil {
				t.Fatalf("RunFrontierLearning(%s) failed: %v", targetID, err)
			}
			if rep.TargetStatus != FrontierStatusOpenUnsolved {
				t.Fatalf("%s TargetStatus = %q, want %q", targetID, rep.TargetStatus, FrontierStatusOpenUnsolved)
			}
			if !rep.MemoryChainValid {
				t.Fatalf("%s MemoryChainValid = false, want true", targetID)
			}
			if rep.TotalLearnedTheorems <= 0 {
				t.Fatalf("%s TotalLearnedTheorems = %d, want > 0", targetID, rep.TotalLearnedTheorems)
			}
			if rep.TotalRefutedHypotheses <= 0 {
				t.Fatalf("%s TotalRefutedHypotheses = %d, want > 0", targetID, rep.TotalRefutedHypotheses)
			}
			flAssertTaxonomy(t, rep)
			mem, err := LoadFrontierMemory(rep.MemoryFile)
			if err != nil {
				t.Fatalf("LoadFrontierMemory(%s): %v", targetID, err)
			}
			flAssertCleanAxioms(t, mem)
		})
	}
}

func TestFrontierLearnerTwinOddPerfectBrocardSmoke(t *testing.T) {
	leanBin := flTestLeanBin(t)

	for _, targetID := range []string{"twin_primes", "odd_perfect", "brocard"} {
		t.Run(targetID, func(t *testing.T) {
			outDir := t.TempDir()
			cfg := FrontierLearnConfig{
				TargetID:           targetID,
				Rounds:             1,
				MaxModBits:         6,
				OutDir:             outDir,
				LeanBin:            leanBin,
				Workers:            2,
				AttemptTargetFirst: true,
			}
			rep, err := RunFrontierLearning(context.Background(), cfg)
			if err != nil {
				t.Fatalf("RunFrontierLearning(%s) failed: %v", targetID, err)
			}
			if rep.TargetStatus != FrontierStatusOpenUnsolved {
				t.Fatalf("%s TargetStatus = %q, want %q", targetID, rep.TargetStatus, FrontierStatusOpenUnsolved)
			}
			if !rep.MemoryChainValid {
				t.Fatalf("%s MemoryChainValid = false, want true", targetID)
			}
			if rep.TotalLearnedTheorems <= 0 {
				t.Fatalf("%s TotalLearnedTheorems = %d, want > 0", targetID, rep.TotalLearnedTheorems)
			}
			if rep.TotalRefutedHypotheses <= 0 {
				t.Fatalf("%s TotalRefutedHypotheses = %d, want > 0", targetID, rep.TotalRefutedHypotheses)
			}
			if rep.ReusedFromMemoryCount != 0 {
				t.Fatalf("%s Round 1 ReusedFromMemoryCount = %d, want 0", targetID, rep.ReusedFromMemoryCount)
			}
			flAssertTaxonomy(t, rep)

			mem, err := LoadFrontierMemory(rep.MemoryFile)
			if err != nil {
				t.Fatalf("LoadFrontierMemory(%s): %v", targetID, err)
			}
			flAssertCleanAxioms(t, mem)

			// Verify cross-run memory reuse on brocard.
			if targetID == "brocard" {
				rep2, err := RunFrontierLearning(context.Background(), cfg)
				if err != nil {
					t.Fatalf("RunFrontierLearning(%s) Round 2 failed: %v", targetID, err)
				}
				if rep2.TargetStatus != FrontierStatusOpenUnsolved {
					t.Fatalf("%s Round 2 TargetStatus = %q, want %q", targetID, rep2.TargetStatus, FrontierStatusOpenUnsolved)
				}
				if !rep2.MemoryChainValid {
					t.Fatalf("%s Round 2 MemoryChainValid = false, want true", targetID)
				}
				if rep2.RoundsCompleted != 2 {
					t.Fatalf("%s Round 2 RoundsCompleted = %d, want 2", targetID, rep2.RoundsCompleted)
				}
				if rep2.ReusedFromMemoryCount <= 0 || rep2.ReusedFromMemoryCount != rep.TotalVerifiedArtifacts {
					t.Fatalf("%s Round 2 ReusedFromMemoryCount = %d, want %d (> 0)", targetID, rep2.ReusedFromMemoryCount, rep.TotalVerifiedArtifacts)
				}
				if rep2.TotalLearnedTheorems < rep.TotalLearnedTheorems {
					t.Fatalf("%s Round 2 TotalLearnedTheorems (%d) regressed below Round 1 (%d)",
						targetID, rep2.TotalLearnedTheorems, rep.TotalLearnedTheorems)
				}
				flAssertTaxonomy(t, rep2)

				mem2, err := LoadFrontierMemory(rep2.MemoryFile)
				if err != nil {
					t.Fatalf("LoadFrontierMemory(%s) Round 2: %v", targetID, err)
				}
				flAssertCleanAxioms(t, mem2)

				seen := make(map[string]int, len(mem2.Entries))
				for _, e := range mem2.Entries {
					if e.RecordType == FrontierRecordRoundSnapshot {
						continue
					}
					key := e.RecordType + ":" + e.Name
					seen[key]++
					if seen[key] > 1 {
						t.Fatalf("%s duplicate persisted entry %q found across rounds (count=%d)", targetID, key, seen[key])
					}
				}
			}
		})
	}
}

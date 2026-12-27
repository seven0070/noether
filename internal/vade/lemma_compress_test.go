package vade

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
)

func TestLemmaCompressDemoEndToEnd(t *testing.T) {
	leanBin := findLeanBinary(t)
	seed, heldOut := DefaultCompressionDemoFixture()

	lib := NewLemmaLibrary()
	for _, l := range seed {
		if err := lib.Add(l); err != nil {
			t.Fatalf("seed lib.Add(%q): %v", l.Name, err)
		}
	}

	outDir := t.TempDir()
	rep, err := RunProofDAGCompression(context.Background(), lib, CompressionConfig{
		OutDir:              outDir,
		LeanBin:             leanBin,
		MinUtility:          0.0,
		MaxPromoted:         8,
		LibraryGrowthWeight: 0.25,
		HeldOutGoals:        heldOut,
	})
	if err != nil {
		t.Fatalf("RunProofDAGCompression failed: %v", err)
	}

	if rep.DAGHash == "" || rep.DAGNodeCount < len(seed) {
		t.Fatalf("expected non-empty DAGHash and DAGNodeCount >= %d, got hash=%q nodes=%d",
			len(seed), rep.DAGHash, rep.DAGNodeCount)
	}
	if rep.CandidatesMined == 0 {
		t.Fatalf("expected CandidatesMined > 0, got 0")
	}
	if rep.CandidatesKernelVerified == 0 {
		t.Fatalf("expected CandidatesKernelVerified > 0, got 0 (candidates=%+v)", rep.Candidates)
	}
	if rep.PromotedCount == 0 {
		t.Fatalf("expected PromotedCount > 0, got 0 (candidates=%+v)", rep.Candidates)
	}
	if rep.RolledBackCount == 0 {
		t.Fatalf("expected RolledBackCount > 0 (bloat/unsound candidates), got 0")
	}
	if rep.HeldOutProofSizeDelta <= 0 {
		t.Fatalf("expected HeldOutProofSizeDelta > 0 (strictly smaller held-out proofs), got baseline=%d compressed=%d delta=%d",
			rep.HeldOutBaselineProofBytes, rep.HeldOutCompressedProofBytes, rep.HeldOutProofSizeDelta)
	}
	if rep.HeldOutSearchCostDelta < 0 {
		t.Fatalf("expected HeldOutSearchCostDelta >= 0, got baseline=%d compressed=%d delta=%d",
			rep.HeldOutBaselineLeanCalls, rep.HeldOutCompressedLeanCalls, rep.HeldOutSearchCostDelta)
	}
	if rep.HeldOutCompressedSolved < rep.HeldOutBaselineSolved {
		t.Fatalf("held-out regression: compressed solved %d < baseline solved %d",
			rep.HeldOutCompressedSolved, rep.HeldOutBaselineSolved)
	}
	if rep.LibraryGrowth != rep.PromotedCount {
		t.Fatalf("LibraryGrowth=%d != PromotedCount=%d", rep.LibraryGrowth, rep.PromotedCount)
	}
	if got := len(lib.All()); got != rep.LibrarySizeBefore+rep.PromotedCount {
		t.Fatalf("len(lib.All())=%d, want %d", got, rep.LibrarySizeBefore+rep.PromotedCount)
	}

	// Verify every promoted candidate has clean Lean 4 axiom audit output.
	promotedChecked := 0
	for _, c := range rep.Candidates {
		if c.Promoted {
			promotedChecked++
			if !c.VerifiedByLean {
				t.Fatalf("promoted candidate %q not VerifiedByLean", c.Candidate.Name)
			}
			if _, aerr := VerifyLeanAxiomOutput(c.Axioms, c.Candidate.Name); aerr != nil {
				t.Fatalf("promoted candidate %q failed VerifyLeanAxiomOutput(%q): %v",
					c.Candidate.Name, c.Axioms, aerr)
			}
			if !lib.Has(c.Candidate.Name) {
				t.Fatalf("promoted candidate %q missing from LemmaLibrary", c.Candidate.Name)
			}
		} else if c.RollbackReason == "" {
			t.Fatalf("rolled-back candidate %q missing explicit RollbackReason", c.Candidate.Name)
		}
	}
	if promotedChecked != rep.PromotedCount {
		t.Fatalf("promotedChecked=%d != PromotedCount=%d", promotedChecked, rep.PromotedCount)
	}

	// Verify report & promoted library files on disk.
	if rep.ReportPath == "" {
		t.Fatal("expected non-empty ReportPath")
	}
	rawRep, err := os.ReadFile(rep.ReportPath)
	if err != nil {
		t.Fatalf("read ReportPath %q: %v", rep.ReportPath, err)
	}
	var diskRep CompressionReport
	if err := json.Unmarshal(rawRep, &diskRep); err != nil {
		t.Fatalf("unmarshal compression_report.json: %v", err)
	}
	if diskRep.PromotedCount != rep.PromotedCount || diskRep.DAGHash != rep.DAGHash {
		t.Fatalf("disk report mismatch: got %+v", diskRep)
	}

	promotedDiskLib := NewLemmaLibrary()
	if err := promotedDiskLib.LoadJSONL(rep.PromotedLibraryPath); err != nil {
		t.Fatalf("load compressed_library.jsonl: %v", err)
	}
	if got := len(promotedDiskLib.All()); got != rep.PromotedCount {
		t.Fatalf("compressed_library.jsonl has %d lemmas, want %d", got, rep.PromotedCount)
	}
}

func TestLemmaCompressTransactionalRollback(t *testing.T) {
	leanBin := findLeanBinary(t)
	seed, heldOut := DefaultCompressionDemoFixture()

	lib := NewLemmaLibrary()
	for _, l := range seed {
		if err := lib.Add(l); err != nil {
			t.Fatalf("seed lib.Add(%q): %v", l.Name, err)
		}
	}
	namesBefore := lib.Names()

	rep, err := RunProofDAGCompression(context.Background(), lib, CompressionConfig{
		OutDir:              t.TempDir(),
		LeanBin:             leanBin,
		MinUtility:          100.0, // strictly higher than any candidate utility -> force rollback
		MaxPromoted:         8,
		LibraryGrowthWeight: 0.25,
		HeldOutGoals:        heldOut,
	})
	if err != nil {
		t.Fatalf("RunProofDAGCompression rollback run failed: %v", err)
	}

	if rep.RolledBackCount == 0 {
		t.Fatalf("expected RolledBackCount > 0, got 0")
	}
	if rep.PromotedCount != 0 {
		t.Fatalf("expected PromotedCount == 0 under MinUtility=100, got %d", rep.PromotedCount)
	}
	if rep.LibraryGrowth != 0 {
		t.Fatalf("expected LibraryGrowth == 0, got %d", rep.LibraryGrowth)
	}
	if got := len(lib.All()); got != rep.LibrarySizeBefore {
		t.Fatalf("transactional rollback violated: len(lib.All())=%d != LibrarySizeBefore=%d", got, rep.LibrarySizeBefore)
	}
	namesAfter := lib.Names()
	if len(namesAfter) != len(namesBefore) {
		t.Fatalf("library names changed after rollback: before=%v after=%v", namesBefore, namesAfter)
	}
	for i := range namesBefore {
		if namesAfter[i] != namesBefore[i] {
			t.Fatalf("library mutated at index %d: before=%q after=%q", i, namesBefore[i], namesAfter[i])
		}
	}

	foundUtilityRollback := false
	for _, c := range rep.Candidates {
		if c.Promoted {
			t.Fatalf("candidate %q unexpectedly promoted under MinUtility=100", c.Candidate.Name)
		}
		if c.RollbackReason == "" {
			t.Fatalf("candidate %q missing RollbackReason", c.Candidate.Name)
		}
		if c.VerifiedByLean && c.RollbackReason == "utility_below_threshold" {
			foundUtilityRollback = true
		}
	}
	if !foundUtilityRollback {
		t.Fatalf("expected at least one verified candidate rolled back with utility_below_threshold")
	}
}

func TestLemmaCompressTrajectoryIntegration(t *testing.T) {
	leanBin := findLeanBinary(t)
	tmpDir := t.TempDir()
	trajPath := filepath.Join(tmpDir, "trajectories.jsonl")

	store, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		t.Fatalf("OpenTrajectoryStore: %v", err)
	}

	entries := []TrajectoryEntry{
		{
			RecordType:     TrajRecordLemmaVerified,
			SearchID:       "traj_compress_1",
			GoalName:       "traj_step_a",
			Statement:      "∀ n : Nat, n ≥ 5 → n * n ≥ 25",
			ProofBody:      "intro n h\nexact Nat.mul_le_mul h h",
			VerifiedByLean: true,
			Axioms:         "'traj_step_a' does not depend on any axioms",
		},
		{
			RecordType:     TrajRecordLemmaVerified,
			SearchID:       "traj_compress_1",
			GoalName:       "traj_step_b",
			Statement:      "∀ n : Nat, n * n ≥ 25 → n * n + 2 ≥ 27",
			ProofBody:      "intro n h\nomega",
			VerifiedByLean: true,
			Axioms:         "'traj_step_b' does not depend on any axioms",
		},
	}
	for _, e := range entries {
		if _, err := store.Append(e); err != nil {
			t.Fatalf("store.Append(%q): %v", e.GoalName, err)
		}
	}

	lib := NewLemmaLibrary()
	outDir := filepath.Join(tmpDir, "out")
	rep, err := RunProofDAGCompression(context.Background(), lib, CompressionConfig{
		TrajectoriesPath:    trajPath,
		OutDir:              outDir,
		LeanBin:             leanBin,
		MinUtility:          0.0,
		MaxPromoted:         8,
		LibraryGrowthWeight: 0.25,
	})
	if err != nil {
		t.Fatalf("RunProofDAGCompression with trajectories failed: %v", err)
	}
	if rep.DAGNodeCount < 2 {
		t.Fatalf("expected DAGNodeCount >= 2 from trajectories, got %d", rep.DAGNodeCount)
	}
	if rep.DAGHash == "" {
		t.Fatal("expected non-empty DAGHash from trajectory compression")
	}
}

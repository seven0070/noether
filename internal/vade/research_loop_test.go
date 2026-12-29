package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func rlFindLeanForTest(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand
		}
	}
	t.Skip("lean binary not found on PATH or $HOME/.elan/bin/lean")
	return ""
}

func TestResearchLoopEqualComputeImprovementLiveLean(t *testing.T) {
	leanBin := rlFindLeanForTest(t)
	outDir := t.TempDir()

	train, heldOut := DefaultExpertLoopFixture()
	lib := NewLemmaLibrary()

	rep, err := RunExpertIterationLoop(context.Background(), lib, ResearchLoopConfig{
		OutDir:              outDir,
		LeanBin:             leanBin,
		MaxGenerations:      2,
		Workers:             4,
		MaxNodesPerGoal:     6,
		MaxLeanCallsPerGoal: 2,
		Seed:                42,
		TrainGoals:          train,
		HeldOutGoals:        heldOut,
	})
	if err != nil {
		t.Fatalf("RunExpertIterationLoop failed: %v", err)
	}

	if !rep.SplitAudit.Passed || !rep.SplitAudit.ZeroExactOverlap || !rep.SplitAudit.ZeroSkeletonOverlap {
		t.Fatalf("expected clean leakage-resistant split audit, got %+v", rep.SplitAudit)
	}
	if rep.ToolchainID == "" {
		t.Fatalf("expected non-empty ToolchainID")
	}
	if rep.GenerationsRun != 2 || len(rep.History) != 3 {
		t.Fatalf("expected GenerationsRun=2 and 3 history records (gen 0..2), got run=%d hist=%d",
			rep.GenerationsRun, len(rep.History))
	}
	if rep.History[0].Decision != "BASELINE" {
		t.Fatalf("expected gen 0 decision=BASELINE, got %q", rep.History[0].Decision)
	}
	if rep.KeptGenerations < 1 {
		t.Fatalf("expected KeptGenerations >= 1, got %d (history=%+v)", rep.KeptGenerations, rep.History)
	}
	if !(rep.BestSolved > rep.BaselineSolved || rep.LeanCallsSaved > 0) {
		t.Fatalf("expected genuine equal-compute gain (BestSolved=%d > BaselineSolved=%d || LeanCallsSaved=%d > 0)",
			rep.BestSolved, rep.BaselineSolved, rep.LeanCallsSaved)
	}
	if rep.SolvedDelta != rep.BestSolved-rep.BaselineSolved {
		t.Fatalf("SolvedDelta mismatch: got %d want %d", rep.SolvedDelta, rep.BestSolved-rep.BaselineSolved)
	}
	if !rep.LineageChainValid {
		t.Fatalf("expected LineageChainValid=true")
	}

	recs, valid, err := VerifyLoopLineageChain(rep.LineageFile)
	if err != nil {
		t.Fatalf("VerifyLoopLineageChain failed: %v", err)
	}
	if !valid || len(recs) != 3 {
		t.Fatalf("expected valid 3-record lineage chain, got valid=%v len=%d", valid, len(recs))
	}

	if rep.BestCheckpointPath == "" || rep.BestCheckpointHash == "" {
		t.Fatalf("expected non-empty BestCheckpointPath and BestCheckpointHash")
	}
	cp, err := LoadExpertCheckpoint(rep.BestCheckpointPath)
	if err != nil {
		t.Fatalf("LoadExpertCheckpoint(%q) failed: %v", rep.BestCheckpointPath, err)
	}
	if cp.CheckpointHash != rep.BestCheckpointHash {
		t.Fatalf("checkpoint hash mismatch: loaded=%s report=%s", cp.CheckpointHash, rep.BestCheckpointHash)
	}
	if cp.Policy == nil || cp.Value == nil {
		t.Fatalf("expected loaded checkpoint to contain non-nil Policy and Value models")
	}
}

func TestResearchLoopRevertAndAuditorVeto(t *testing.T) {
	// 1. Tie or regression must REVERT cleanly.
	cleanAudit := GenerationAudit{
		Passed:             true,
		LeakageClean:       true,
		AllSoundnessGates:  true,
		VerifiedProofCount: 4,
	}
	decTie, reasonTie := rlDecideRatchet(rlEvalSummary{
		Solved:     4,
		Total:      6,
		LeanCalls:  8,
		ProofBytes: 120,
		Audit:      cleanAudit,
	}, 4, 8, 120)
	if decTie != "REVERT" {
		t.Fatalf("expected REVERT on exact tie, got %q (%s)", decTie, reasonTie)
	}

	decRegress, reasonRegress := rlDecideRatchet(rlEvalSummary{
		Solved:     3,
		Total:      6,
		LeanCalls:  6,
		ProofBytes: 80,
		Audit:      cleanAudit,
	}, 4, 8, 120)
	if decRegress != "REVERT" {
		t.Fatalf("expected REVERT on solved regression, got %q (%s)", decRegress, reasonRegress)
	}

	// 2. Independent Auditor Veto must override even an apparent solved-count improvement.
	dirtySplit := LeakageAuditReport{
		Passed:              false,
		ZeroExactOverlap:    true,
		ZeroSkeletonOverlap: false,
		LeakDetails:         "skeleton collision detected",
	}
	fakeResult := &ANDORSearchResult{
		Outcome: &LeanProofOutcome{
			Name:            "fake_goal",
			EpistemicStatus: "PROVED",
			VerifiedByLean:  true,
		},
		SoundnessGate: SoundnessGateResult{
			Passed:         false,
			FailureReasons: []string{"axiom audit failed: sorryAx"},
		},
		TrajectoryValid: false,
	}
	vetoAudit := AuditGenerationOutcome(dirtySplit, []*ANDORSearchResult{fakeResult}, "lean-test")
	if vetoAudit.Passed || vetoAudit.LeakageClean || vetoAudit.AllSoundnessGates || len(vetoAudit.VetoReasons) < 2 {
		t.Fatalf("expected AuditGenerationOutcome to veto dirty split + failed soundness gate, got %+v", vetoAudit)
	}

	decVeto, reasonVeto := rlDecideRatchet(rlEvalSummary{
		Solved:     6,
		Total:      6,
		LeanCalls:  6,
		ProofBytes: 50,
		Audit:      vetoAudit,
	}, 1, 12, 50)
	if decVeto != "REVERT" || !strings.Contains(strings.ToLower(reasonVeto), "auditor veto") {
		t.Fatalf("expected hard auditor veto REVERT, got decision=%q reason=%q", decVeto, reasonVeto)
	}

	// 3. VerifyLoopLineageChain accepts valid chain and rejects 1-byte tampering.
	tmpDir := t.TempDir()
	lineagePath := filepath.Join(tmpDir, "loop_lineage.jsonl")

	r0, err := rlAppendLineageRecord(lineagePath, rlLineageGenesisHash, GenerationRecord{
		Generation:       0,
		Decision:         "BASELINE",
		DecisionReason:   "baseline",
		HeldOutSolved:    1,
		HeldOutTotal:     6,
		HeldOutLeanCalls: 12,
		Audit:            cleanAudit,
		NextAgenda:       "focus linear_arithmetic",
	})
	if err != nil {
		t.Fatalf("append gen 0: %v", err)
	}
	if _, err := rlAppendLineageRecord(lineagePath, r0.EntryHash, GenerationRecord{
		Generation:       1,
		Decision:         "REVERT",
		DecisionReason:   "auditor veto: failed gate",
		HeldOutSolved:    1,
		HeldOutTotal:     6,
		HeldOutLeanCalls: 12,
		Audit:            vetoAudit,
		NextAgenda:       "retain baseline",
	}); err != nil {
		t.Fatalf("append gen 1: %v", err)
	}

	recs, valid, err := VerifyLoopLineageChain(lineagePath)
	if err != nil || !valid || len(recs) != 2 {
		t.Fatalf("expected valid 2-entry chain, got valid=%v len=%d err=%v", valid, len(recs), err)
	}

	// Flip 1 byte inside the JSONL payload (changing "baseline" -> "baselinf").
	raw, err := os.ReadFile(lineagePath)
	if err != nil {
		t.Fatalf("read lineage: %v", err)
	}
	idx := strings.Index(string(raw), `"baseline"`)
	if idx < 0 {
		t.Fatalf("expected substring %q in lineage file", `"baseline"`)
	}
	tampered := append([]byte(nil), raw...)
	tampered[idx+len(`"baselin`)] = 'f'
	if err := os.WriteFile(lineagePath, tampered, 0o644); err != nil {
		t.Fatalf("write tampered lineage: %v", err)
	}

	_, tamperedValid, terr := VerifyLoopLineageChain(lineagePath)
	if terr == nil && tamperedValid {
		t.Fatalf("expected VerifyLoopLineageChain to reject 1-byte tampered file")
	}
}

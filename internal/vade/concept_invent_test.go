package vade

import (
	"context"
	"os"
	"path/filepath"
	"testing"
	"time"
)

func ciFindLeanForTest(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 concept invention test in short/fast mode")
	}
	leanBin, err := ciResolveLeanBin("")
	if err != nil {
		t.Skipf("Lean 4 binary not available: %v", err)
	}
	return leanBin
}

func TestConceptInvent_FullPipelineAndZeroGlobalState(t *testing.T) {
	leanBin := ciFindLeanForTest(t)
	outDir := t.TempDir()

	candidates, heldOut := DefaultConceptInventionFixture()
	if len(candidates) != 8 {
		t.Fatalf("DefaultConceptInventionFixture candidates = %d, want 8", len(candidates))
	}
	if len(heldOut) != 6 {
		t.Fatalf("DefaultConceptInventionFixture heldOut = %d, want 6", len(heldOut))
	}

	rep, err := RunConceptInvention(context.Background(), candidates, heldOut, ConceptInventOptions{
		OutDir:      outDir,
		LeanBin:     leanBin,
		MinNovelty:  0.25,
		MinUtility:  0.5,
		MaxPromoted: 4,
		MaxCalls:    2,
		Seed:        42,
		Timeout:     60 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunConceptInvention failed: %v", err)
	}

	if rep.TotalCandidates != 8 {
		t.Fatalf("TotalCandidates = %d, want 8", rep.TotalCandidates)
	}
	if rep.PassedElaboration != 6 {
		t.Fatalf("PassedElaboration = %d, want 6 (outcomes=%+v)", rep.PassedElaboration, rep.Outcomes)
	}
	if rep.PassedFilters != 4 {
		t.Fatalf("PassedFilters = %d, want 4 (outcomes=%+v)", rep.PassedFilters, rep.Outcomes)
	}
	if rep.PromotedCount != 2 {
		t.Fatalf("PromotedCount = %d, want 2 (outcomes=%+v)", rep.PromotedCount, rep.Outcomes)
	}
	if rep.RejectedCount != 6 {
		t.Fatalf("RejectedCount = %d, want 6", rep.RejectedCount)
	}
	if len(rep.PromotedNames) != 2 || rep.PromotedNames[0] != "isSquareMod4" || rep.PromotedNames[1] != "binomGap" {
		t.Fatalf("PromotedNames = %v, want [isSquareMod4 binomGap]", rep.PromotedNames)
	}
	if !rep.RejectedLeftZeroGlobalState {
		t.Fatalf("RejectedLeftZeroGlobalState = false, want true")
	}
	if !rep.RegistryChainValid || rep.RegistryEntries != 2 {
		t.Fatalf("RegistryChainValid=%v RegistryEntries=%d, want true and 2", rep.RegistryChainValid, rep.RegistryEntries)
	}
	if rep.BaselineHeldOutSolved != 2 {
		t.Fatalf("BaselineHeldOutSolved = %d, want 2", rep.BaselineHeldOutSolved)
	}
	if rep.PromotedHeldOutSolved != 6 {
		t.Fatalf("PromotedHeldOutSolved = %d, want 6", rep.PromotedHeldOutSolved)
	}
	if rep.HeldOutSolvedDelta != 4 {
		t.Fatalf("HeldOutSolvedDelta = %d, want 4", rep.HeldOutSolvedDelta)
	}
	if rep.TotalLeanCallsWithPromoted >= rep.TotalLeanCallsBaseline {
		t.Fatalf("expected fewer Lean calls with promoted concepts (%d) than baseline (%d)",
			rep.TotalLeanCallsWithPromoted, rep.TotalLeanCallsBaseline)
	}

	wantRejects := map[string]string{
		"doublePlusOne":    ConceptRejectLowUtility,
		"sqMod4Dup":        ConceptRejectLowNovelty,
		"alwaysTruePred":   ConceptRejectTrivial,
		"inconsistentEven": ConceptRejectInconsistent,
		"illTypedConcept":  ConceptRejectElab,
		"sorrySmuggler":    ConceptRejectForbiddenToken,
	}
	for _, o := range rep.Outcomes {
		if wantCode, isRejected := wantRejects[o.CandidateName]; isRejected {
			if o.Promoted {
				t.Fatalf("candidate %q was promoted, want rejected (%s)", o.CandidateName, wantCode)
			}
			if o.RejectCode != wantCode {
				t.Fatalf("candidate %q RejectCode = %q, want %q (reason=%q)", o.CandidateName, o.RejectCode, wantCode, o.RejectReason)
			}
			if !o.ZeroGlobalStateVerified || o.RegistrySnapshotBefore != o.RegistrySnapshotAfter {
				t.Fatalf("rejected candidate %q mutated global state: before=%q after=%q verified=%v",
					o.CandidateName, o.RegistrySnapshotBefore, o.RegistrySnapshotAfter, o.ZeroGlobalStateVerified)
			}
		} else {
			if !o.Promoted {
				t.Fatalf("candidate %q was rejected (%s: %s), want promoted", o.CandidateName, o.RejectCode, o.RejectReason)
			}
			if o.Utility == nil || !o.Utility.EqualComputeVerified || !o.Utility.AllProofsSoundnessChecked {
				t.Fatalf("promoted candidate %q missing verified utility: %+v", o.CandidateName, o.Utility)
			}
		}
	}

	valid, count, err := VerifyConceptRegistryChain(rep.RegistryPath)
	if err != nil || !valid || count != 2 {
		t.Fatalf("VerifyConceptRegistryChain(%q) = (valid=%v, count=%d, err=%v), want (true, 2, nil)",
			rep.RegistryPath, valid, count, err)
	}
	for _, p := range []string{rep.ReportJSONPath, rep.ReportMDPath, rep.RegistryPath} {
		if info, err := os.Stat(p); err != nil || info.Size() == 0 {
			t.Fatalf("expected non-empty output file %q (err=%v)", p, err)
		}
	}
}

func TestConceptInvent_EvaluateConceptUtilityEqualCompute(t *testing.T) {
	leanBin := ciFindLeanForTest(t)
	candidates, heldOut := DefaultConceptInventionFixture()

	opts := ConceptInventOptions{
		LeanBin:  leanBin,
		MaxCalls: 2,
		Timeout:  60 * time.Second,
	}

	goodEval, err := EvaluateConceptUtility(context.Background(), candidates[0], heldOut, opts)
	if err != nil {
		t.Fatalf("EvaluateConceptUtility(isSquareMod4) error: %v", err)
	}
	if !goodEval.EqualComputeVerified || !goodEval.AllProofsSoundnessChecked {
		t.Fatalf("expected EqualComputeVerified & AllProofsSoundnessChecked, got %+v", goodEval)
	}
	if goodEval.BaselineSolved != 2 || goodEval.WithConceptSolved != 4 || goodEval.SolvedDelta != 2 {
		t.Fatalf("unexpected goodEval counts: %+v", goodEval)
	}
	if goodEval.UtilityScore <= 0.5 {
		t.Fatalf("expected positive UtilityScore > 0.5, got %.4f", goodEval.UtilityScore)
	}

	zeroEval, err := EvaluateConceptUtility(context.Background(), candidates[2], heldOut, opts)
	if err != nil {
		t.Fatalf("EvaluateConceptUtility(doublePlusOne) error: %v", err)
	}
	if !zeroEval.EqualComputeVerified || !zeroEval.AllProofsSoundnessChecked {
		t.Fatalf("expected EqualComputeVerified & AllProofsSoundnessChecked, got %+v", zeroEval)
	}
	if zeroEval.SolvedDelta != 0 || zeroEval.CallsSaved != 0 || zeroEval.UtilityScore >= 0 {
		t.Fatalf("expected zero-lift negative utility for doublePlusOne, got %+v", zeroEval)
	}
}

func TestConceptInvent_RejectedOnlyLeavesNoRegistryFile(t *testing.T) {
	leanBin := ciFindLeanForTest(t)
	outDir := t.TempDir()
	candidates, heldOut := DefaultConceptInventionFixture()
	rejectedOnly := candidates[2:] // 6 candidates that all fail filters or utility

	rep, err := RunConceptInvention(context.Background(), rejectedOnly, heldOut, ConceptInventOptions{
		OutDir:      outDir,
		LeanBin:     leanBin,
		MinNovelty:  0.25,
		MinUtility:  0.5,
		MaxPromoted: 4,
		MaxCalls:    2,
		Seed:        42,
		Timeout:     60 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunConceptInvention(rejectedOnly) error: %v", err)
	}
	if rep.PromotedCount != 0 || rep.RejectedCount != len(rejectedOnly) {
		t.Fatalf("Promoted=%d Rejected=%d, want 0 and %d", rep.PromotedCount, rep.RejectedCount, len(rejectedOnly))
	}
	if !rep.RejectedLeftZeroGlobalState {
		t.Fatalf("RejectedLeftZeroGlobalState = false, want true")
	}
	regPath := filepath.Join(outDir, "concept_registry.jsonl")
	if _, err := os.Stat(regPath); !os.IsNotExist(err) {
		t.Fatalf("expected no registry file when all candidates rejected, got err=%v", err)
	}
	for _, o := range rep.Outcomes {
		if o.RegistrySnapshotBefore != "EMPTY" || o.RegistrySnapshotAfter != "EMPTY" || !o.ZeroGlobalStateVerified {
			t.Fatalf("expected EMPTY->EMPTY snapshot for %q, got %+v", o.CandidateName, o)
		}
	}
}

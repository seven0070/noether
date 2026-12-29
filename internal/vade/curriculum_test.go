package vade

import (
	"os"
	"context"
	"os/exec"
	"testing"
)

// curriculumDepProposer proves `target_uses_helper` ONLY when `helper_base` is
// already present in `prior`, demonstrating Pass-2 frontier carryover rescue.
type curriculumDepProposer struct{}

func (curriculumDepProposer) Propose(_ context.Context, conj LeanConjecture, prior []VerifiedLemma, _ int, _ string) (string, error) {
	if conj.Name == "helper_base" {
		return "intro n\nomega", nil
	}
	if conj.Name == "target_uses_helper" {
		for _, l := range prior {
			if l.Name == "helper_base" {
				return "intro n\nhave h := helper_base n\nomega", nil
			}
		}
		// Deliberately fail in Pass 1 before helper_base exists.
		return "exact False.elim (by omega)", nil
	}
	return "omega", nil
}

func TestRunCurriculumBatchRescuesDependentConjectureInPass2(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	// Submit target_uses_helper BEFORE helper_base with workers=1 so Pass 1
	// cannot prove target_uses_helper yet, then Pass 1 proves helper_base,
	// and Pass 2 rescues target_uses_helper automatically!
	conjs := []LeanConjecture{
		{Name: "target_uses_helper", Statement: "∀ n : Nat, (2 * n + 2) % 2 = 0", Domain: "number_theory", MaxAttempts: 1},
		{Name: "helper_base", Statement: "∀ n : Nat, (2 * n) % 2 = 0", Domain: "number_theory", MaxAttempts: 1},
	}

	lib := NewLemmaLibrary()
	rep, err := RunCurriculumBatch(context.Background(), conjs, lib, curriculumDepProposer{}, nil, BatchConfig{
		Workers:          1,
		LeanBin:          leanBin,
		OutDir:           t.TempDir(),
		MaxContextLemmas: 16,
	}, 2)
	if err != nil {
		t.Fatalf("RunCurriculumBatch failed: %v", err)
	}
	if rep.PassesRun != 2 {
		t.Fatalf("expected 2 passes run, got %d", rep.PassesRun)
	}
	if rep.TotalProved != 2 || rep.TotalUnknown != 0 {
		t.Fatalf("expected 2/2 proved after Pass 2 rescue, got proved=%d unknown=%d", rep.TotalProved, rep.TotalUnknown)
	}
	if len(rep.CarryoverRescued) != 1 || rep.CarryoverRescued[0] != "target_uses_helper" {
		t.Fatalf("expected target_uses_helper in CarryoverRescued, got %v", rep.CarryoverRescued)
	}
	if rep.Outcomes[0].Name != "target_uses_helper" || rep.Outcomes[1].Name != "helper_base" {
		t.Fatalf("expected original ordering preserved, got %q, %q", rep.Outcomes[0].Name, rep.Outcomes[1].Name)
	}
}

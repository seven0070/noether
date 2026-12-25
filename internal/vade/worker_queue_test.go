package vade

import (
	"context"
	"testing"
)

func TestRunProofBatchParallelRaceSafe(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	lib := NewLemmaLibrary()
	mem := NewStrategyMemory()
	guided := NewMemoryGuidedProposer(OfflineTacticProposer{}, mem)

	conjs := []LeanConjecture{
		{Name: "wq_even2_mod2", Statement: "∀ n : Nat, (2 * n) % 2 = 0", Domain: "number_theory"},
		{Name: "wq_add_comm", Statement: "∀ a b : Nat, a + b = b + a", Domain: "algebra"},
		{Name: "wq_odd_false_trap", Statement: "∀ n : Nat, (2 * n + 1) % 2 = 0", Domain: "false_traps"},
		{Name: "wq_mul_zero", Statement: "∀ n : Nat, n * 0 = 0", Domain: "algebra"},
	}

	outcomes, err := RunProofBatch(context.Background(), conjs, lib, guided, OfflinePatternDecomposer{}, BatchConfig{
		Workers:          3,
		LeanBin:          leanBin,
		OutDir:           outDir,
		Decompose:        true,
		DecomposeOpts:    DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: 3, SubAttempts: 4},
		MaxContextLemmas: 8,
	})
	if err != nil {
		t.Fatalf("RunProofBatch failed: %v", err)
	}
	if len(outcomes) != len(conjs) {
		t.Fatalf("expected %d outcomes, got %d", len(conjs), len(outcomes))
	}

	// Deterministic output ordering must match input order.
	for i, conj := range conjs {
		if outcomes[i].Name != conj.Name {
			t.Fatalf("outcome[%d].Name = %q, want %q", i, outcomes[i].Name, conj.Name)
		}
	}

	proved, refuted := 0, 0
	for _, o := range outcomes {
		if o.EpistemicStatus == "PROVED" && o.VerifiedByLean {
			proved++
		} else if o.EpistemicStatus == "REFUTED" && o.VerifiedByLean {
			refuted++
		} else {
			t.Fatalf("unexpected outcome: %+v", o)
		}
	}
	if proved != 3 || refuted != 1 {
		t.Fatalf("expected 3 proved + 1 refuted, got proved=%d refuted=%d", proved, refuted)
	}
	if outcomes[2].Attempts != 0 {
		t.Fatalf("expected 0 attempts for trap wq_odd_false_trap, got %d", outcomes[2].Attempts)
	}
	if got := len(lib.Names()); got != 3 {
		t.Fatalf("expected 3 verified lemmas in library, got %d (%v)", got, lib.Names())
	}
}

package vade

import (
	"context"
	"path/filepath"
	"testing"
)

func TestStrategyMemoryPersistenceAndSafety(t *testing.T) {
	sig1 := ExtractStatementSignature("∀ n : Nat, (2 * n) % 2 = 0")
	sig2 := ExtractStatementSignature("∀ m : Nat, (4 * m) % 2 = 0")
	if sig1 != sig2 {
		t.Fatalf("expected structurally identical signatures, got %q vs %q", sig1, sig2)
	}

	mem := NewStrategyMemory()
	// Unsafe tactic must be rejected.
	if err := mem.RecordSuccess(sig1, "number_theory", "sorry"); err == nil {
		t.Fatal("expected sorry tactic to be rejected by StrategyMemory")
	}

	if err := mem.RecordSuccess(sig1, "number_theory", "omega"); err != nil {
		t.Fatalf("RecordSuccess failed: %v", err)
	}
	mem.RecordFailure(sig1, "number_theory", "rfl", "tactic rfl failed")
	mem.RecordFailure(sig1, "number_theory", "rfl", "tactic rfl failed again")
	if !mem.IsKnownFailure(sig1, "rfl") {
		t.Fatal("expected rfl to be marked IsKnownFailure after 2 failures and 0 successes")
	}
	if mem.IsKnownFailure(sig1, "omega") {
		t.Fatal("omega must not be marked IsKnownFailure")
	}

	path := filepath.Join(t.TempDir(), "strategy.jsonl")
	if err := mem.SaveJSONL(path); err != nil {
		t.Fatalf("SaveJSONL failed: %v", err)
	}
	mem2 := NewStrategyMemory()
	if err := mem2.LoadJSONL(path); err != nil {
		t.Fatalf("LoadJSONL failed: %v", err)
	}
	top := mem2.TopStrategies(sig1, "number_theory", 3)
	if len(top) != 1 || top[0] != "omega" {
		t.Fatalf("round-trip TopStrategies mismatch: %v", top)
	}
}

func TestMemoryGuidedProposerReusesWinningTactic(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	ctx := context.Background()
	lib := NewLemmaLibrary()
	mem := NewStrategyMemory()

	innerCalls := 0
	inner := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		innerCalls++
		return "omega", nil
	}}
	guided := NewMemoryGuidedProposer(inner, mem)

	// Theorem 1: cold memory -> calls inner once, learns "omega".
	out1, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:      "mem_even2_mod2",
		Statement: "∀ n : Nat, (2 * n) % 2 = 0",
		Domain:    "number_theory",
	}, lib, guided, leanBin, outDir)
	if err != nil || out1.EpistemicStatus != "PROVED" {
		t.Fatalf("theorem 1 failed: out=%+v err=%v", out1, err)
	}
	if innerCalls != 1 {
		t.Fatalf("expected 1 inner call on cold memory, got %d", innerCalls)
	}

	// Theorem 2: same structural signature -> served directly from StrategyMemory with 0 inner calls!
	out2, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:      "mem_even4_mod2",
		Statement: "∀ m : Nat, (4 * m) % 2 = 0",
		Domain:    "number_theory",
	}, lib, guided, leanBin, outDir)
	if err != nil || out2.EpistemicStatus != "PROVED" {
		t.Fatalf("theorem 2 failed: out=%+v err=%v", out2, err)
	}
	if innerCalls != 1 {
		t.Fatalf("expected 0 extra inner calls on warm memory (total 1), got %d", innerCalls)
	}
	if guided.Hits() < 1 {
		t.Fatalf("expected MemoryGuidedProposer Hits >= 1, got %d", guided.Hits())
	}
}

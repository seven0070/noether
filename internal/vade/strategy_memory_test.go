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

func TestStrategyMemoryArityAndReplayGuards(t *testing.T) {
	sig2 := ExtractStatementSignature("∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b")
	sig4 := ExtractStatementSignature("∀ a b c d : Nat, (a + b) * (c + d) = a * c + a * d + b * c + b * d")
	if sig2 == sig4 {
		t.Fatalf("expected distinct signatures for 2-var vs 4-var statements, both got %q", sig2)
	}
	sigParen := ExtractStatementSignature("∀ (a b : Nat) (c : Nat), a + b + c = c + b + a")
	if countLeadingForallBinders("∀ (a b : Nat) (c : Nat), a + b + c = c + b + a") != 3 {
		t.Fatalf("expected arity 3 for parenthesized binder group, got sig=%q", sigParen)
	}
	sigChain := ExtractStatementSignature("∀ a : Nat, ∀ b : Nat, a + b = b + a")
	if countLeadingForallBinders("∀ a : Nat, ∀ b : Nat, a + b = b + a") != 2 {
		t.Fatalf("expected arity 2 for chained forall, got sig=%q", sigChain)
	}

	// Ensure multi-line `have` and long tactics are NOT replayed.
	if isReplayableTactic("intro a b\nhave h : a = a := rfl\nexact h") {
		t.Fatal("expected multi-line tactic with `have` to be non-replayable")
	}
	if isReplayableTactic("intro a\nexact Nat.add_zero a\n-- line 3\nomega") {
		t.Fatal("expected >2 line tactic to be non-replayable")
	}
	if !isReplayableTactic("omega") {
		t.Fatal("expected short tactic `omega` to be replayable")
	}

	mem := NewStrategyMemory()
	// Record a 4-var intro tactic and a theorem-specific `have` tactic.
	if err := mem.RecordSuccess(sig4, "algebra", "intro a b c d"); err != nil {
		t.Fatalf("RecordSuccess 4-var failed: %v", err)
	}
	if err := mem.RecordSuccess(sig2, "algebra", "intro a b\nhave h : a = a := rfl\nomega"); err != nil {
		t.Fatalf("RecordSuccess have failed: %v", err)
	}
	// Also record a short tactic on sig2 that fails on attempt 1 so we verify attempt 2 hits Inner.
	if err := mem.RecordSuccess(sig2, "algebra", "rfl"); err != nil {
		t.Fatalf("RecordSuccess rfl failed: %v", err)
	}

	innerCalls := 0
	var seenAttempt int
	inner := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, _ string) (string, error) {
		innerCalls++
		seenAttempt = attempt
		return "omega", nil
	}}
	guided := NewMemoryGuidedProposer(inner, mem)
	conj2 := LeanConjecture{
		Name:      "two_var_conj",
		Statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b",
		Domain:    "algebra",
	}

	// Attempt 1 should replay short `rfl` (skipping both 4-var `intro a b c d` and multi-line `have`).
	tac1, err := guided.Propose(context.Background(), conj2, nil, 1, "")
	if err != nil {
		t.Fatalf("attempt 1 errored: %v", err)
	}
	if tac1 != "rfl" {
		t.Fatalf("attempt 1 expected short replay `rfl`, got %q", tac1)
	}
	if innerCalls != 0 {
		t.Fatalf("attempt 1 should not call Inner, got %d", innerCalls)
	}

	// Attempt 2 MUST fall through to Inner (never burn attempts 2..N on cached replay).
	tac2, err := guided.Propose(context.Background(), conj2, nil, 2, "rfl failed")
	if err != nil {
		t.Fatalf("attempt 2 errored: %v", err)
	}
	if tac2 != "omega" || innerCalls != 1 || seenAttempt != 2 {
		t.Fatalf("attempt 2 expected Inner call with omega, got tac=%q innerCalls=%d seenAttempt=%d", tac2, innerCalls, seenAttempt)
	}
}

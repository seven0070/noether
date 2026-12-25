package vade

import (
	"context"
	"testing"
)

func TestEscalatingProposerRoutingAndStats(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	mem := NewStrategyMemory()

	primary := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		if conj.Name == "esc_hard_thm" {
			return "rfl", nil // Fails on attempts 1..2 -> triggers escalation on attempt 3.
		}
		return "omega", nil
	}}
	escalated := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "omega", nil
	}}

	ep := NewEscalatingProposer(mem, primary, escalated, 2)

	// 1. Exact prelude match -> served by OfflineHits (0 Primary, 0 Escalated).
	out1, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:      "esc_prelude_hit",
		Statement: "∀ n : Nat, (2 * n) % 2 = 0",
		Domain:    "number_theory",
	}, lib, ep, leanBin, outDir)
	if err != nil || out1.EpistemicStatus != "PROVED" {
		t.Fatalf("prelude hit failed: out=%+v err=%v", out1, err)
	}
	st := ep.Stats()
	if st.OfflineHits != 1 || st.PrimaryCalls != 0 || st.EscalatedCalls != 0 {
		t.Fatalf("expected OfflineHits=1 Primary=0 Escalated=0, got %+v", st)
	}

	// 2. Hard theorem fails primary on attempts 1..2, escalates on attempt 3 and proves.
	out2, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:        "esc_hard_thm",
		Statement:   "∀ a b : Nat, a + b + 0 = b + a",
		Domain:      "algebra",
		MaxAttempts: 4,
	}, lib, ep, leanBin, outDir)
	if err != nil || out2.EpistemicStatus != "PROVED" {
		t.Fatalf("escalated theorem failed: out=%+v err=%v", out2, err)
	}
	st = ep.Stats()
	if st.PrimaryCalls != 2 || st.EscalatedCalls != 1 {
		t.Fatalf("expected PrimaryCalls=2 EscalatedCalls=1, got %+v", st)
	}
}

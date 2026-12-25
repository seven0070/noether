package vade

import (
	"context"
	"strings"
	"testing"
)

func TestProveWithTreeSearchBacktracksAndRefutes(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	// 1. Branch 1 fails ("direct"), branch 2 receives the "induction" hint and succeeds.
	outDir := t.TempDir()
	lib := NewLemmaLibrary()
	p := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, prevErr string) (string, error) {
		if strings.Contains(prevErr, "induction") {
			return "intro n\ninduction n with\n| zero => decide\n| succ k ih =>\n  have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k\n  rw [h]\n  omega", nil
		}
		return "rfl", nil // Dead-end branch 1.
	}}

	out, err := ProveWithTreeSearch(ctx, LeanConjecture{
		Name:      "tree_pow2_gt_n",
		Statement: "∀ n : Nat, n < 2 ^ n",
		Domain:    "induction",
	}, lib, p, nil, leanBin, outDir, TreeSearchOptions{
		Branches:          3,
		AttemptsPerBranch: 1,
	})
	if err != nil {
		t.Fatalf("ProveWithTreeSearch errored: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
		t.Fatalf("expected PROVED via branch 2 backtracking, got %+v", out)
	}
	if out.TreeBranchesTried != 2 {
		t.Fatalf("expected TreeBranchesTried == 2, got %d", out.TreeBranchesTried)
	}

	// 2. False claim must still be caught by Stair 7 with 0 branches / 0 proposer calls.
	never := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatal("proposer must not be called for false claim in ProveWithTreeSearch")
		return "", nil
	}}
	refOut, err := ProveWithTreeSearch(ctx, LeanConjecture{
		Name:      "tree_false_claim",
		Statement: "∀ n : Nat, (2 * n + 1) % 2 = 0",
	}, lib, never, nil, leanBin, outDir, TreeSearchOptions{})
	if err != nil {
		t.Fatalf("false claim errored: %v", err)
	}
	if refOut.EpistemicStatus != "REFUTED" || !refOut.VerifiedByLean || refOut.TreeBranchesTried != 0 {
		t.Fatalf("expected REFUTED with 0 branches, got %+v", refOut)
	}
}

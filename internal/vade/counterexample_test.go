package vade

import (
	"context"
	"os"
	"testing"
)

func TestHuntNatCounterexample(t *testing.T) {
	falseCases := []string{
		"∀ n : Nat, (2 * n + 1) * (2 * n + 1) % 4 = 0",
		"∀ a b : Nat, a + b = a * b",
		"∀ n : Nat, n < 10 → n * n < 50",
		"∀ a b : Nat, a - b = b - a",
		"1 = 2",
		"∀ (a b : Nat), a + b < a",
		"∀ a : Nat, ∀ b : Nat, a * b ≥ a + b",
		"∀ n : Nat, n < 300 → n * n < 50000",
		"∀ a b c d e : Nat, a + b + c + d + e ≤ 10",
	}
	for _, stmt := range falseCases {
		res := HuntNatCounterexample(stmt)
		if !res.Supported || !res.Found {
			t.Errorf("expected counterexample for %q, got %+v", stmt, res)
		}
		if res.Summary == "" {
			t.Errorf("expected non-empty summary for %q", stmt)
		}
	}

	trueCases := []string{
		"∀ n : Nat, (2 * n) * (2 * n) % 4 = 0",
		"∀ a b : Nat, a + b = b + a",
		"∀ n : Nat, n < 5 → n * n < 25",
		"(2 * 3 + 1) % 2 = 1",
	}
	for _, stmt := range trueCases {
		res := HuntNatCounterexample(stmt)
		if !res.Supported || res.Found {
			t.Errorf("expected no counterexample for true claim %q, got %+v", stmt, res)
		}
	}

	unsupportedCases := []string{
		"∀ x : Int, x = x",
		"∀ a b c d e f g : Nat, a + b + c + d + e + f + g = 0",
		"∀ n : Nat, foo n = n",
	}
	for _, stmt := range unsupportedCases {
		res := HuntNatCounterexample(stmt)
		if res.Supported {
			t.Errorf("expected unsupported for %q, got %+v", stmt, res)
		}
	}
}

func TestProveConjectureLoopRefutesBeforeProposer(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	ctx := context.Background()
	lib := NewLemmaLibrary()

	calls := 0
	neverCall := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		calls++
		t.Fatalf("proposer must NOT be called for counterexample-refuted conjecture %q", conj.Name)
		return "", nil
	}}

	falseConjs := []LeanConjecture{
		{Name: "odd_sq_mod4_false", Statement: "∀ n : Nat, (2 * n + 1) * (2 * n + 1) % 4 = 0"},
		{Name: "add_eq_mul_false", Statement: "∀ a b : Nat, a + b = a * b"},
		{Name: "bounded_sq_false", Statement: "∀ n : Nat, n < 10 → n * n < 50"},
		{Name: "rat_amgm_missing_pos_false", Statement: "∀ (a b : Rat), 2 ≤ a / b + b / a"},
		{Name: "list_append_comm_false", Statement: "∀ (α : Type) (xs ys : List α), xs ++ ys = ys ++ xs"},
		{Name: "group_abelian_false", Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x y, op x y = op y x"},
	}

	for _, conj := range falseConjs {
		out, err := ProveConjectureLoop(ctx, conj, lib, neverCall, leanBin, outDir)
		if err != nil {
			t.Fatalf("ProveConjectureLoop(%q) errored: %v", conj.Name, err)
		}
		if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean {
			t.Fatalf("expected REFUTED+VerifiedByLean for %q, got %+v", conj.Name, out)
		}
		if out.Attempts != 0 {
			t.Fatalf("expected 0 attempts for %q, got %d", conj.Name, out.Attempts)
		}
		if out.Counterexample == "" {
			t.Fatalf("expected non-empty Counterexample for %q", conj.Name)
		}
		if out.LeanPath == "" {
			t.Fatalf("expected LeanPath for %q", conj.Name)
		}
		if _, statErr := os.Stat(out.LeanPath); statErr != nil {
			t.Fatalf("expected refutation .lean file %q to exist: %v", out.LeanPath, statErr)
		}
	}

	if calls != 0 {
		t.Fatalf("expected 0 proposer calls, got %d", calls)
	}
	if len(lib.Names()) != 0 {
		t.Fatalf("expected library to stay empty after refutations, got %v", lib.Names())
	}

	// SkipCounterexample: true MUST bypass hunting and invoke the proposer.
	skipCalls := 0
	counting := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		skipCalls++
		return "rfl", nil
	}}
	skipOut, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:               "skip_cex_test",
		Statement:          "1 = 2",
		MaxAttempts:        1,
		SkipCounterexample: true,
	}, lib, counting, leanBin, outDir)
	if err != nil {
		t.Fatalf("SkipCounterexample loop errored: %v", err)
	}
	if skipCalls != 1 {
		t.Fatalf("expected proposer to be called once with SkipCounterexample, got %d", skipCalls)
	}
	if skipOut.EpistemicStatus != "UNKNOWN" {
		t.Fatalf("expected UNKNOWN when skipping counterexample on false claim, got %+v", skipOut)
	}
}

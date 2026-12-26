package vade

import (
	"context"
	"strings"
	"testing"
)

func TestOfflinePatternDecomposer(t *testing.T) {
	ctx := context.Background()
	d := OfflinePatternDecomposer{}

	// 1. Quantified conjunction.
	subs, err := d.Decompose(ctx, LeanConjecture{
		Name:      "even_and_zero",
		Statement: "∀ n : Nat, (2 * n) % 2 = 0 ∧ (3 * n + 0) = 3 * n",
		Domain:    "nat",
	}, nil, "")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if len(subs) != 2 {
		t.Fatalf("expected 2 sub-lemmas, got %d (%+v)", len(subs), subs)
	}
	if subs[0].Name != "even_and_zero_left" || subs[0].Statement != "∀ n : Nat, (2 * n) % 2 = 0" {
		t.Fatalf("unexpected left sub-lemma: %+v", subs[0])
	}
	if subs[1].Name != "even_and_zero_right" || subs[1].Statement != "∀ n : Nat, (3 * n + 0) = 3 * n" {
		t.Fatalf("unexpected right sub-lemma: %+v", subs[1])
	}

	// 2. Ground conjunction with ASCII /\.
	subs, err = d.Decompose(ctx, LeanConjecture{
		Name:      "ground_conj",
		Statement: `1 + 1 = 2 /\ 2 + 2 = 4`,
	}, nil, "")
	if err != nil || len(subs) != 2 {
		t.Fatalf("expected 2 ground sub-lemmas, got %+v err=%v", subs, err)
	}
	if subs[0].Statement != "1 + 1 = 2" || subs[1].Statement != "2 + 2 = 4" {
		t.Fatalf("unexpected ground split: %+v", subs)
	}

	// 3. Conjunction inside parens / implication / existential / quantifier must NOT be split.
	noSplit := []string{
		"∀ n : Nat, n < 10 → (n = n ∧ n + 0 = n)",
		"∀ n : Nat, (n = n ∧ n + 0 = n)",
		"∀ n : Nat, (2 * n) % 2 = 0",
		"∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3",
		`forall n : Nat, exists p : Nat, n < p /\ NoetherPrime p /\ p % 4 = 3`,
		"∃ x y : Int, x = y ∧ y = x",
		"∀ n : Nat, exists (p : Nat), n < p ∧ NoetherPrime p",
	}
	for _, stmt := range noSplit {
		_, body := splitLeadingForallPrefix(stmt)
		if l, r, ok := splitTopLevelConjunction(body); ok {
			t.Errorf("splitTopLevelConjunction(%q) must not split, got left=%q right=%q", body, l, r)
		}
		got, gerr := d.Decompose(ctx, LeanConjecture{Name: "nosplit", Statement: stmt}, nil, "")
		if gerr != nil {
			t.Fatalf("unexpected error on %q: %v", stmt, gerr)
		}
		if len(got) != 0 {
			t.Errorf("expected no split for %q, got %+v", stmt, got)
		}
	}

	// 4. Genuine top-level conjunction after leading ∀ prefix still splits cleanly
	// (including when an identifier merely contains "exists" as a substring).
	_, bodySub := splitLeadingForallPrefix("∀ exists_n : Nat, exists_n = exists_n ∧ exists_n + 0 = exists_n")
	if l, r, ok := splitTopLevelConjunction(bodySub); !ok || l != "exists_n = exists_n" || r != "exists_n + 0 = exists_n" {
		t.Fatalf("expected clean split for non-keyword identifier, got ok=%v left=%q right=%q", ok, l, r)
	}
}

type scriptedDecomposer struct {
	fn func(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, lastErr string) ([]LeanConjecture, error)
}

func (s scriptedDecomposer) Decompose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, lastErr string) ([]LeanConjecture, error) {
	return s.fn(ctx, conj, prior, lastErr)
}

func TestProveWithDecompositionEndToEnd(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	// Part A: Offline conjunction decomposition (zero AI keys).
	// `omega` and `decide` both fail directly on this conjunction, forcing decomposition;
	// `_left` proves via `omega`, `_right` proves via `simp`, and main assembles via `exact ⟨_left n, _right n⟩`.
	outDirA := t.TempDir()
	libA := NewLemmaLibrary()
	conjA := LeanConjecture{
		Name:        "even_and_listlen",
		Statement:   "∀ n : Nat, (2 * n) % 2 = 0 ∧ [n, n].length = 2",
		Domain:      "number_theory",
		MaxAttempts: 4,
	}
	outA, err := ProveWithDecomposition(ctx, conjA, libA, OfflineTacticProposer{}, OfflinePatternDecomposer{}, leanBin, outDirA, DecomposeOptions{
		DirectAttempts: 2,
		MaxSubLemmas:   3,
		SubAttempts:    4,
	})
	if err != nil {
		t.Fatalf("Part A errored: %v", err)
	}
	if outA.EpistemicStatus != "PROVED" || !outA.VerifiedByLean {
		t.Fatalf("Part A expected PROVED, got %+v", outA)
	}
	if !outA.Decomposed || len(outA.SubLemmas) != 2 {
		t.Fatalf("Part A expected Decomposed=true with 2 sub-lemmas, got %+v", outA)
	}
	if len(outA.UsedLemmas) == 0 {
		t.Fatalf("Part A expected UsedLemmas to reference helpers, got %+v", outA)
	}
	if len(libA.Names()) != 3 {
		t.Fatalf("Part A expected 3 lemmas in library (2 helpers + main), got %v", libA.Names())
	}

	// Part B: False helper hallucination defense — Stair 7 catches fake helper while true helper succeeds.
	outDirB := t.TempDir()
	libB := NewLemmaLibrary()
	proposerB := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, prior []VerifiedLemma, _ int, _ string) (string, error) {
		switch conj.Name {
		case "even_sq_helper":
			return "intro n\nhave h : (2 * n) * (2 * n) = 4 * (n * n) := by rw [Nat.mul_assoc, Nat.mul_left_comm n 2 n, ← Nat.mul_assoc]\nrw [h]\nomega", nil
		case "sum_sq_main":
			if len(prior) == 0 {
				return "rfl", nil // Force direct phase to fail so decomposition triggers.
			}
			return "intro n m\nhave h := even_sq_helper n\nomega", nil
		default:
			return "omega", nil
		}
	}}
	decompB := scriptedDecomposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ string) ([]LeanConjecture, error) {
		return []LeanConjecture{
			{Name: "fake_hallucinated_helper", Statement: "∀ n : Nat, n = n + 1"},
			{Name: "even_sq_helper", Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0"},
		}, nil
	}}
	outB, err := ProveWithDecomposition(ctx, LeanConjecture{
		Name:        "sum_sq_main",
		Statement:   "∀ n m : Nat, ((2 * n) * (2 * n) + 2 * m) % 2 = 0",
		MaxAttempts: 2,
	}, libB, proposerB, decompB, leanBin, outDirB, DecomposeOptions{
		DirectAttempts: 1,
		MaxSubLemmas:   3,
		SubAttempts:    2,
	})
	if err != nil {
		t.Fatalf("Part B errored: %v", err)
	}
	if outB.EpistemicStatus != "PROVED" || !outB.VerifiedByLean || !outB.Decomposed {
		t.Fatalf("Part B expected Decomposed+PROVED, got %+v", outB)
	}
	if len(outB.RefutedSubLemmas) != 1 || outB.RefutedSubLemmas[0] != "fake_hallucinated_helper" {
		t.Fatalf("Part B expected fake_hallucinated_helper in RefutedSubLemmas, got %+v", outB.RefutedSubLemmas)
	}
	if len(outB.SubLemmas) != 1 || outB.SubLemmas[0] != "even_sq_helper" {
		t.Fatalf("Part B expected even_sq_helper in SubLemmas, got %+v", outB.SubLemmas)
	}
	if !strings.Contains(strings.Join(outB.UsedLemmas, ","), "even_sq_helper") {
		t.Fatalf("Part B expected UsedLemmas to include even_sq_helper, got %v", outB.UsedLemmas)
	}

	// Part C: False main conjecture is refuted by Stair 7 with 0 decomposer calls.
	outDirC := t.TempDir()
	libC := NewLemmaLibrary()
	decompCalls := 0
	decompC := scriptedDecomposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ string) ([]LeanConjecture, error) {
		decompCalls++
		return nil, nil
	}}
	outC, err := ProveWithDecomposition(ctx, LeanConjecture{
		Name:      "false_main_claim",
		Statement: "∀ n : Nat, (2 * n + 1) % 2 = 0",
	}, libC, OfflineTacticProposer{}, decompC, leanBin, outDirC, DecomposeOptions{})
	if err != nil {
		t.Fatalf("Part C errored: %v", err)
	}
	if outC.EpistemicStatus != "REFUTED" || outC.Decomposed {
		t.Fatalf("Part C expected REFUTED with Decomposed=false, got %+v", outC)
	}
	if decompCalls != 0 {
		t.Fatalf("Part C expected 0 decomposer calls, got %d", decompCalls)
	}
}

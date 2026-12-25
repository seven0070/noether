package vade

import (
	"context"
	"os/exec"
	"testing"
)

type duplicateStubGenerator struct {
	calls int
}

func (g *duplicateStubGenerator) Generate(_ context.Context, _ string, _ int, _ []VerifiedLemma, _ []string, _ int) ([]LeanConjecture, error) {
	g.calls++
	return []LeanConjecture{
		// Exact duplicate of a prelude lemma under a different name:
		{Name: "renamed_even_sq", Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0", Domain: "number_theory"},
		// Invalid identifier (dotted):
		{Name: "Bad.Ident", Statement: "∀ n : Nat, n = n", Domain: "algebra"},
		// Forbidden token in statement:
		{Name: "bad_sorry_stmt", Statement: "∀ n : Nat, n = n -- sorry", Domain: "algebra"},
		// Genuinely novel true theorem:
		{Name: "novel_add_zero_comm", Statement: "∀ a b : Nat, a + b + 0 = b + a", Domain: "algebra"},
	}, nil
}

func TestParseGeneratedConjecturesFiltersUnsafe(t *testing.T) {
	raw := "```json\n" + `[
		{"name": "disc_r1_valid", "statement": "∀ n : Nat, (4 * n) % 4 = 0", "domain": "number_theory"},
		{"name": "Bad.Dotted", "statement": "∀ n : Nat, n = n", "domain": "algebra"},
		{"name": "disc_r1_evil", "statement": "∀ n : Nat, sorry", "domain": "algebra"},
		{"name": "disc_r1_ok2", "statement": "∀ a b : Nat, a + b = b + a"}
	]` + "\n```"

	got, err := parseGeneratedConjectures(raw, "mixed", 10)
	if err != nil {
		t.Fatalf("parseGeneratedConjectures failed: %v", err)
	}
	if len(got) != 2 {
		t.Fatalf("expected 2 valid conjectures, got %d: %+v", len(got), got)
	}
	if got[0].Name != "disc_r1_valid" || got[0].Domain != "number_theory" {
		t.Fatalf("unexpected first conjecture: %+v", got[0])
	}
	if got[1].Name != "disc_r1_ok2" || got[1].Domain != "mixed" {
		t.Fatalf("unexpected second conjecture: %+v", got[1])
	}
}

func TestRunDiscoveryLoopOfflineEndToEnd(t *testing.T) {
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	before := len(lib.Names())

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "mixed",
			Rounds:             2,
			CandidatesPerRound: 4,
			MaxAttempts:        3,
			Batch: BatchConfig{
				Workers:          2,
				LeanBin:          leanBin,
				OutDir:           t.TempDir(),
				Decompose:        true,
				DecomposeOpts:    DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: 3, SubAttempts: 3},
				MaxContextLemmas: 16,
			},
		},
		lib,
		OfflineConjectureGenerator{},
		OfflineTacticProposer{},
		OfflinePatternDecomposer{},
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	if rep.RoundsCompleted != 2 {
		t.Fatalf("expected 2 rounds completed, got %d", rep.RoundsCompleted)
	}
	if rep.TotalProved < 5 {
		t.Fatalf("expected at least 5 newly proved theorems across 2 rounds, got %d (report=%+v)", rep.TotalProved, rep)
	}
	if rep.TotalRefuted < 2 {
		t.Fatalf("expected at least 2 refuted false traps, got %d", rep.TotalRefuted)
	}
	if rep.ZeroCallRefutations != rep.TotalRefuted {
		t.Fatalf("expected all refutations to be zero-call, got %d/%d", rep.ZeroCallRefutations, rep.TotalRefuted)
	}
	if rep.LibrarySizeAfter <= before {
		t.Fatalf("expected library to grow beyond %d, got %d", before, rep.LibrarySizeAfter)
	}
}

func TestRunDiscoveryLoopDeduplicatesRenamedStatements(t *testing.T) {
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	gen := &duplicateStubGenerator{}

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "mixed",
			Rounds:             2,
			CandidatesPerRound: 4,
			MaxAttempts:        2,
			Batch: BatchConfig{
				Workers: 1,
				LeanBin: leanBin,
				OutDir:  t.TempDir(),
			},
		},
		lib,
		gen,
		OfflineTacticProposer{},
		nil,
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	// Round 1 should skip 3 invalid/duplicate candidates and prove 1 novel theorem.
	// Round 2 should skip all 4 because novel_add_zero_comm is already seen.
	if rep.TotalProved != 1 {
		t.Fatalf("expected exactly 1 novel proved theorem, got %d", rep.TotalProved)
	}
	if rep.TotalSkipped != 7 {
		t.Fatalf("expected 7 skipped duplicates/invalid across 2 rounds, got %d", rep.TotalSkipped)
	}
}

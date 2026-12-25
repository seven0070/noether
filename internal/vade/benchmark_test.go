package vade

import (
	"context"
	"testing"
)

func TestFrontierBenchmarkSuiteValidity(t *testing.T) {
	suite := FrontierBenchmarkSuite()
	if len(suite) != 12 {
		t.Fatalf("expected 12 frontier benchmark cases, got %d", len(suite))
	}
	seen := make(map[string]bool)
	expTrue, expFalse := 0, 0
	for _, c := range suite {
		if err := ValidateLeanIdent(c.Conjecture.Name); err != nil {
			t.Errorf("invalid benchmark name %q: %v", c.Conjecture.Name, err)
		}
		if err := ValidateLeanStatement(c.Conjecture.Statement); err != nil {
			t.Errorf("invalid benchmark statement for %q: %v", c.Conjecture.Name, err)
		}
		if seen[c.Conjecture.Name] {
			t.Errorf("duplicate benchmark name %q", c.Conjecture.Name)
		}
		seen[c.Conjecture.Name] = true
		if c.ExpectRefuted {
			expFalse++
		} else {
			expTrue++
		}
	}
	if expTrue != 9 || expFalse != 3 {
		t.Fatalf("expected 9 true + 3 false traps, got %d true + %d false", expTrue, expFalse)
	}
}

func TestFrontierBenchmarkOffline(t *testing.T) {
	leanBin := findLeanBinary(t)
	lib := NewLemmaLibrary()
	suite := FrontierBenchmarkSuite()

	rep, err := RunFrontierBenchmark(context.Background(), suite, lib, OfflineTacticProposer{}, OfflinePatternDecomposer{}, BatchConfig{
		Workers:          2,
		LeanBin:          leanBin,
		OutDir:           t.TempDir(),
		Decompose:        true,
		DecomposeOpts:    DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: 3, SubAttempts: 4},
		MaxContextLemmas: 16,
	})
	if err != nil {
		t.Fatalf("RunFrontierBenchmark failed: %v", err)
	}
	if rep.Total != 12 || rep.ExpectedTrue != 9 || rep.ExpectedFalse != 3 {
		t.Fatalf("unexpected totals in report: %+v", rep)
	}
	if rep.FalseCatchRate != 1.0 || rep.ZeroCallRefutations != 3 {
		t.Fatalf("expected 3/3 false traps caught with 0 calls, got catch=%v zero=%d", rep.FalseCatchRate, rep.ZeroCallRefutations)
	}
	if rep.Proved < 1 {
		t.Fatalf("expected at least 1 offline theorem proved, got %d", rep.Proved)
	}
}

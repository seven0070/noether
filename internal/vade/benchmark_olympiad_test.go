package vade

import (
	"os"
	"context"
	"os/exec"
	"testing"
)

func TestSelectBenchmarkSuiteAndCounts(t *testing.T) {
	oly, err := SelectBenchmarkSuite("olympiad30")
	if err != nil {
		t.Fatalf("SelectBenchmarkSuite(olympiad30) failed: %v", err)
	}
	if len(oly) != 30 {
		t.Fatalf("expected 30 problems in olympiad30, got %d", len(oly))
	}
	traps := 0
	seen := make(map[string]bool)
	for _, c := range oly {
		if seen[c.Conjecture.Name] {
			t.Fatalf("duplicate conjecture name %q in olympiad30", c.Conjecture.Name)
		}
		seen[c.Conjecture.Name] = true
		if err := ValidateLeanIdent(c.Conjecture.Name); err != nil {
			t.Fatalf("invalid ident %q: %v", c.Conjecture.Name, err)
		}
		if err := ValidateLeanStatement(c.Conjecture.Statement); err != nil {
			t.Fatalf("invalid statement for %q: %v", c.Conjecture.Name, err)
		}
		if c.ExpectRefuted {
			traps++
		}
	}
	if traps != 5 {
		t.Fatalf("expected 5 false traps in olympiad30, got %d", traps)
	}

	intSuite, err := SelectBenchmarkSuite("int")
	if err != nil || len(intSuite) != 10 {
		t.Fatalf("expected 10 problems in int suite, got %d (err=%v)", len(intSuite), err)
	}

	if _, err := SelectBenchmarkSuite("nonexistent"); err == nil {
		t.Fatalf("expected error for unknown suite")
	}
}

func TestCompareBenchmarkReportsDetectsGainsAndRegressions(t *testing.T) {
	base := &BenchmarkReport{
		Proved:        2,
		Refuted:       1,
		TrueProveRate: 0.5,
		ElapsedMs:     1000,
		Outcomes: []LeanProofOutcome{
			{Name: "t1", EpistemicStatus: "PROVED", VerifiedByLean: true},
			{Name: "t2", EpistemicStatus: "PROVED", VerifiedByLean: true},
			{Name: "t3", EpistemicStatus: "UNKNOWN", VerifiedByLean: false},
			{Name: "trap1", EpistemicStatus: "REFUTED", VerifiedByLean: true},
		},
	}
	curr := &BenchmarkReport{
		Proved:        2,
		Refuted:       1,
		TrueProveRate: 0.5,
		ElapsedMs:     800,
		Outcomes: []LeanProofOutcome{
			{Name: "t1", EpistemicStatus: "PROVED", VerifiedByLean: true},
			{Name: "t2", EpistemicStatus: "UNKNOWN", VerifiedByLean: false}, // regression
			{Name: "t3", EpistemicStatus: "PROVED", VerifiedByLean: true},   // newly proved
			{Name: "trap1", EpistemicStatus: "REFUTED", VerifiedByLean: true},
		},
	}
	cmp := CompareBenchmarkReports(base, curr)
	if len(cmp.NewlyProved) != 1 || cmp.NewlyProved[0] != "t3" {
		t.Fatalf("expected newly_proved=[t3], got %v", cmp.NewlyProved)
	}
	if len(cmp.Regressions) != 1 || cmp.Regressions[0] != "t2" {
		t.Fatalf("expected regressions=[t2], got %v", cmp.Regressions)
	}
	if cmp.ElapsedDeltaMs != -200 {
		t.Fatalf("expected elapsed_delta_ms=-200, got %d", cmp.ElapsedDeltaMs)
	}
}

func TestRunIntBenchmarkSuiteOfflineWithPrelude(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	suite := IntBenchmarkSuite()
	for i := range suite {
		suite[i].Conjecture.MaxAttempts = 2
	}

	rep, err := RunFrontierBenchmark(context.Background(), suite, lib, OfflineTacticProposer{}, OfflinePatternDecomposer{}, BatchConfig{
		Workers:          2,
		LeanBin:          leanBin,
		OutDir:           t.TempDir(),
		Decompose:        true,
		MaxContextLemmas: 32,
	})
	if err != nil {
		t.Fatalf("RunFrontierBenchmark(int) failed: %v", err)
	}
	if rep.Proved != 7 || rep.Refuted != 3 || rep.ZeroCallRefutations != 3 {
		t.Fatalf("expected 7/7 proved and 3/3 zero-call refuted on IntBenchmarkSuite offline+prelude, got proved=%d refuted=%d zero_call=%d",
			rep.Proved, rep.Refuted, rep.ZeroCallRefutations)
	}
}

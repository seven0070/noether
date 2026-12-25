package vade

import (
	"context"
	"os/exec"
	"testing"
)

func TestHuntCounterexampleFibFactChoose(t *testing.T) {
	// False Fibonacci, Factorial, and Binomial claims must be caught immediately!
	falseClaims := []struct {
		name string
		stmt string
	}{
		{"fib_double_trap", "∀ n : Nat, noetherFib (n + 1) = 2 * noetherFib n"},
		{"fact_le_pow2_trap", "∀ n : Nat, noetherFact n ≤ 2 ^ n"},
		{"choose_central_eq_pow2_trap", "∀ n : Nat, noetherChoose (2 * n) n = 2 ^ n"},
	}

	for _, tc := range falseClaims {
		res := HuntCounterexample(tc.stmt)
		if !res.Supported || !res.Found {
			t.Fatalf("expected counterexample for %s (%q), got %+v", tc.name, tc.stmt, res)
		}
	}

	// True identity must NOT trigger false positive.
	trueStmt := "∀ n : Nat, noetherFib (n + 2) = noetherFib (n + 1) + noetherFib n"
	if res := HuntCounterexample(trueStmt); !res.Supported || res.Found {
		t.Fatalf("unexpected counterexample for true Fibonacci recurrence: %+v", res)
	}

	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	// Verify end-to-end 0-call Lean 4 refutation of all 3 false claims!
	lib := NewLemmaLibrary()
	for _, tc := range falseClaims {
		out, err := ProveConjectureLoop(context.Background(), LeanConjecture{
			Name:        tc.name,
			Statement:   tc.stmt,
			Domain:      "combinatorics",
			MaxAttempts: 2,
		}, lib, OfflineTacticProposer{}, leanBin, t.TempDir())
		if err != nil {
			t.Fatalf("ProveConjectureLoop(%s) failed: %v", tc.name, err)
		}
		if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
			t.Fatalf("expected 0-call Lean-verified REFUTED for %s, got %+v", tc.name, out)
		}
	}
}

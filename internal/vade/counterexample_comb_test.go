package vade

import (
	"os"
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
		{"let_rec_fib_shifted_multiline", "let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\n∀ (n : Nat), fib (n + 2) < 2 ^ n"},
		{"let_rec_fib_shifted_folded", "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), fib (n + 2) < 2 ^ n"},
	}

	for _, tc := range falseClaims {
		res := HuntCounterexample(tc.stmt)
		if !res.Supported || !res.Found {
			t.Fatalf("expected counterexample for %s (%q), got %+v", tc.name, tc.stmt, res)
		}
	}

	// True identities must NOT trigger false positives.
	for _, trueStmt := range []string{
		"∀ n : Nat, noetherFib (n + 2) = noetherFib (n + 1) + noetherFib n",
		"let rec tri : Nat → Nat\n  | 0 => 0\n  | n + 1 => tri n + (n + 1)\n∀ (n : Nat), 8 * tri n + 1 = (2 * n + 1) * (2 * n + 1)",
	} {
		if res := HuntCounterexample(trueStmt); !res.Supported || res.Found {
			t.Fatalf("unexpected counterexample for true recurrence %q: %+v", trueStmt, res)
		}
	}

	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	// Verify end-to-end 0-call Lean 4 refutation of all false claims!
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

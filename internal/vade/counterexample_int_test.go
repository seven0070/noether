package vade

import (
	"context"
	"os/exec"
	"testing"
)

func TestHuntIntCounterexampleAndLeanRefutation(t *testing.T) {
	// False signed Int claims that are TRUE for Nat but FALSE for negative Int!
	falseIntClaims := []string{
		"∀ a : Int, 0 ≤ a",
		"∀ a b : Int, a ≤ a + b",
		"∀ a : Int, a * a * a ≥ 0",
		"∀ a b : Int, a + b ≥ a * b",
	}
	for _, stmt := range falseIntClaims {
		res := HuntCounterexample(stmt)
		if !res.Supported || !res.Found || !res.IsSigned {
			t.Fatalf("expected signed Int counterexample for %q, got %+v", stmt, res)
		}
	}

	// True signed Int claims must NOT produce false positives.
	trueIntClaims := []string{
		"∀ a : Int, 0 ≤ a * a",
		"∀ a b : Int, 2 * a * b ≤ a * a + b * b",
		"∀ a b : Int, (a - b) * (a + b) = a * a - b * b",
	}
	for _, stmt := range trueIntClaims {
		res := HuntCounterexample(stmt)
		if !res.Supported || res.Found {
			t.Fatalf("unexpected counterexample for true Int claim %q: %+v", stmt, res)
		}
	}

	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	// End-to-end zero-call Lean 4 refutation of a false Int claim (true on Nat, false on Int!).
	lib := NewLemmaLibrary()
	out, err := ProveConjectureLoop(context.Background(), LeanConjecture{
		Name:        "int_cube_nonneg_trap",
		Statement:   "∀ a : Int, 0 ≤ a * a * a",
		Domain:      "int",
		MaxAttempts: 2,
	}, lib, OfflineTacticProposer{}, leanBin, t.TempDir())
	if err != nil {
		t.Fatalf("ProveConjectureLoop failed: %v", err)
	}
	if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
		t.Fatalf("expected zero-call Lean-verified REFUTED, got %+v", out)
	}
}

package vade

import (
	"os"
	"context"
	"os/exec"
	"testing"
)

func TestHuntIntCounterexampleAndLeanRefutation(t *testing.T) {
	// False signed Int claims that are TRUE for Nat but FALSE for negative Int,
	// plus signed divisibility and Int.ofNat/.toNat roundtrip traps!
	falseIntClaims := []string{
		"∀ a : Int, 0 ≤ a",
		"∀ a b : Int, a ≤ a + b",
		"∀ a : Int, a * a * a ≥ 0",
		"∀ a b : Int, a + b ≥ a * b",
		"∀ (a b : Int), 4 ∣ ((a + b) ^ 4 - (a ^ 4 + b ^ 4))",
		"∀ (z : Int), Int.ofNat z.toNat = z",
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
		"∀ (a b : Int), 3 ∣ ((a + b) ^ 3 - (a ^ 3 + b ^ 3))",
		"∀ (z : Int), z ≥ 0 → Int.ofNat z.toNat = z",
	}
	for _, stmt := range trueIntClaims {
		res := HuntCounterexample(stmt)
		if !res.Supported || res.Found {
			t.Fatalf("unexpected counterexample for true Int claim %q: %+v", stmt, res)
		}
	}

	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	// End-to-end zero-call Lean 4 refutation of false Int claims (signed cube, signed ∣, Int.ofNat/.toNat).
	lib := NewLemmaLibrary()
	for _, tc := range []struct {
		name string
		stmt string
	}{
		{"int_cube_nonneg_trap", "∀ a : Int, 0 ≤ a * a * a"},
		{"int_dvd_mod4_trap", "∀ (a b : Int), 4 ∣ ((a + b) ^ 4 - (a ^ 4 + b ^ 4))"},
		{"int_ofnat_tonat_trap", "∀ (z : Int), Int.ofNat z.toNat = z"},
	} {
		out, err := ProveConjectureLoop(context.Background(), LeanConjecture{
			Name:        tc.name,
			Statement:   tc.stmt,
			Domain:      "int",
			MaxAttempts: 2,
		}, lib, OfflineTacticProposer{}, leanBin, t.TempDir())
		if err != nil {
			t.Fatalf("ProveConjectureLoop(%s) failed: %v", tc.name, err)
		}
		if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
			t.Fatalf("expected zero-call Lean-verified REFUTED for %s, got %+v", tc.name, out)
		}
	}
}

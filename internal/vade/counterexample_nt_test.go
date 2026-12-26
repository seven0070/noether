package vade

import (
	"context"
	"strings"
	"testing"
)

func TestCounterexamplePrimeDivisibilityAndGCDEndToEnd(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	// Never-called proposer guarantees 0 AI / proposer calls on all 6 refutations!
	never := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("proposer must not be invoked on false number theory trap %q", conj.Name)
		return "", nil
	}}

	traps := []struct {
		name        string
		stmt        string
		wantWitness string
	}{
		{
			name:        "trap_euler_prime_poly",
			stmt:        "∀ n : Nat, NoetherPrime (n * n + n + 41)",
			wantWitness: "n=40",
		},
		{
			name:        "trap_mersenne_m11",
			stmt:        "∀ p : Nat, NoetherPrime p → NoetherPrime (2 ^ p - 1)",
			wantWitness: "p=11",
		},
		{
			name:        "trap_fermat_f5",
			stmt:        "∀ n : Nat, NoetherPrime (2 ^ (2 ^ n) + 1)",
			wantWitness: "n=5",
		},
		{
			name:        "trap_divisibility_6",
			stmt:        "∀ n : Nat, 6 ∣ n * (n + 1)",
			wantWitness: "n=1",
		},
		{
			name:        "trap_gcd_coprime_sum_odd",
			stmt:        "∀ a b : Nat, Nat.gcd a b = 1 → (a + b) % 2 = 1",
			wantWitness: "a=1, b=1",
		},
		{
			name:        "trap_prime_plus_one_div3",
			stmt:        "∀ p : Nat, NoetherPrime p → 3 ∣ p + 1",
			wantWitness: "p=3",
		},
	}

	for _, tc := range traps {
		t.Run(tc.name, func(t *testing.T) {
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:      tc.name,
				Statement: tc.stmt,
				Domain:    "primes",
			}, NewLemmaLibrary(), never, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
				t.Fatalf("expected zero-call Lean-verified REFUTED, got %+v", out)
			}
			if out.Counterexample != tc.wantWitness {
				t.Fatalf("expected minimal witness %q, got %q", tc.wantWitness, out.Counterexample)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("refutation used sorryAx: %s", out.Axioms)
			}
		})
	}
}

func TestCounterexampleDoesNotFalselyRefuteTruePrimeOrDivisibilityTheorems(t *testing.T) {
	trueStmts := []string{
		"∀ p : Nat, NoetherPrime p → 5 ≤ p → (p * p) % 24 = 1",
		"∀ n : Nat, 2 ∣ n * (n + 1)",
		"∀ n : Nat, Nat.gcd (noetherFib n) (noetherFib (n + 1)) = 1",
		"∀ n : Nat, 1 ≤ noetherFact n",
	}
	for _, stmt := range trueStmts {
		cex := HuntCounterexample(stmt)
		if cex.Found {
			t.Fatalf("falsely found counterexample %q for TRUE theorem %q", cex.Summary, stmt)
		}
	}
}

func TestCounterexampleShrinksLargePhase2Witness(t *testing.T) {
	// Fails for any n >= 135 (outside 1-var Phase 1 grid [0..128], found in Phase 2 at 150,
	// then shrunk cleanly to the exact minimal witness n=135!).
	cex := HuntNatCounterexample("∀ n : Nat, n < 135")
	if !cex.Supported || !cex.Found {
		t.Fatalf("expected counterexample for n < 135, got %+v", cex)
	}
	if cex.Assignments["n"] != 135 {
		t.Fatalf("expected shrunk minimal witness n=135, got %s", cex.Summary)
	}
}

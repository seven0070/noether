package vade

import (
	"context"
	"strings"
	"testing"
)

func TestQuotientSynthesizerProvesUnseenAndOlympiadTheoremsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	// Covers all 4 general engines:
	//  - Engine 1 (Nat Z/MZ): Fermat mod 7, mod 30, Legendre 3-squares mod 8, unseen cube mod 9
	//  - Engine 2 (Diophantine mod-m obstruction): Pell mod 3 + unseen 2-var mod 4 obstruction
	//  - Engine 3 (Signed Int CRT divisibility): Pythagorean 60-divisibility (4->8 lift + 3 + 5), 7-cubes
	//  - Engine 4 (Prime-power p -> p^2 lift): 7 -> 49 and unseen 3 -> 9 sum of squares
	cases := []struct {
		name string
		stmt string
	}{
		{"q_fermat_7", "∀ n : Nat, (n ^ 7) % 7 = n % 7"},
		{"q_fifth_mod30", "∀ n : Nat, (n ^ 5) % 30 = n % 30"},
		{"q_legendre_3sq_mod8", "∀ a b c : Nat, (a * a + b * b + c * c) % 8 ≠ 7"},
		{"q_unseen_sum_2cubes_mod9", "∀ a b : Nat, (a * a * a + b * b * b) % 9 ≠ 4"},
		{"q_pell_mod3", "∀ x y : Nat, x * x ≠ 3 * y * y + 2"},
		{"q_unseen_dioph_mod4", "∀ a b c : Nat, a * a + b * b ≠ 4 * c + 3"},
		{"q_int_pyth_60", "∀ a b c : Int, a * a + b * b = c * c → (60 : Int) ∣ a * b * c"},
		{"q_int_seven_cubes", "∀ a b c : Int, (7 : Int) ∣ a * a * a + b * b * b + c * c * c → (7 : Int) ∣ a * b * c"},
		{"q_lift_7_49", "∀ a b : Nat, (a * a + b * b) % 7 = 0 → (a * a + b * b) % 49 = 0"},
		{"q_unseen_lift_3_9", "∀ a b : Nat, (a * a + b * b) % 3 = 0 → (a * a + b * b) % 9 = 0"},
		{"q_unseen_int_div6_uncond", "∀ n : Int, (6 : Int) ∣ n * (n + 1) * (n + 2)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeQuotientProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeQuotientProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:        tc.name,
				Statement:   tc.stmt,
				Domain:      "number_theory",
				MaxAttempts: 2,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v", out)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
		})
	}
}

func TestQuotientSynthesizerRejectsFalseClaimsCleanly(t *testing.T) {
	falseStmts := []string{
		"∀ n : Nat, (n ^ 4) % 4 = n % 4",
		"∀ a b : Nat, (a * a + b * b) % 4 ≠ 2",
		"∀ x y : Nat, x * x ≠ 2 * y * y + 1",
		"∀ a b c : Int, a * a + b * b = c * c → (7 : Int) ∣ a * b * c",
		"∀ a b : Nat, (a * a + b * b) % 5 = 0 → (a * a + b * b) % 25 = 0",
	}
	for _, stmt := range falseStmts {
		if body, ok := SynthesizeQuotientProof(stmt); ok {
			t.Fatalf("synthesizer must NOT emit proof for false statement %q, got:\n%s", stmt, body)
		}
	}
}

package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// gcdDescentSynthTestProposer wraps SynthesizeGCDDescentProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type gcdDescentSynthTestProposer struct{}

func (gcdDescentSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeGCDDescentProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeGCDDescentProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestGCDDescentSynthesizerProvesDiverseTheoremsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// Engine 1: General Affine Linear Bézout / Euclidean GCD & Unimodular 2-Var GCD
		{"gcd_imo1959_p1", "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1"},
		{"gcd_imo1959_p1_reordered", "∀ k : Nat, 1 = Nat.gcd (4 + k * 21) (3 + 14 * k)"},
		{"gcd_affine_3n2_5n3", "∀ n : Nat, Nat.gcd (3 * n + 2) (5 * n + 3) = 1"},
		{"gcd_affine_6n5_4n3", "∀ n : Nat, Nat.gcd (6 * n + 5) (4 * n + 3) = 1"},
		{"gcd_affine_g2", "∀ n : Nat, Nat.gcd (4 * n + 2) (6 * n + 4) = 2"},
		{"gcd_affine_g3", "∀ n : Nat, Nat.gcd (9 * n + 6) (15 * n + 9) = 3"},
		{"gcd_consec_n1_n2", "∀ n : Nat, Nat.gcd (n + 1) (n + 2) = 1"},
		{"gcd_affine_mod_elim_6n1_6n5", "∀ n : Nat, Nat.gcd (6 * n + 1) (6 * n + 5) = 1"},
		{"gcd_affine_mod_elim_g2", "∀ n : Nat, Nat.gcd (4 * n + 2) (4 * n + 6) = 2"},
		{"gcd_affine_odd_and_two", "∀ n : Nat, Nat.gcd (2 * n + 1) 2 = 1"},
		{"gcd_const_6_9", "Nat.gcd 6 9 = 3"},
		{"gcd_const_zero_mul", "∀ n : Nat, Nat.gcd (0 * n + 6) (0 * n + 9) = 3"},
		{"gcd_poly_shift_coprime", "∀ n k : Nat, Nat.gcd (k * n + 1) n = 1"},
		{"gcd_poly_shift_sq_coprime", "∀ n : Nat, Nat.gcd (n ^ 2 + 1) n = 1"},
		{"gcd_2var_shift_add", "∀ a b : Nat, Nat.gcd (a + b) a = Nat.gcd a b"},
		{"gcd_2var_unimodular_2ab", "∀ a b : Nat, Nat.gcd (2 * a + b) (a + b) = Nat.gcd a b"},
		{"gcd_2var_unimodular_both_sides", "∀ a b : Nat, Nat.gcd (3 * a + 2 * b) (2 * a + b) = Nat.gcd (a + b) b"},
		{"gcd_2var_poly_shift_kb", "∀ a b k : Nat, Nat.gcd (a + k * b) b = Nat.gcd a b"},

		// Engine 2: General Homogeneous GCD-Power Divisibility
		{"gcd_pow_sq_mul_f30", "∀ a b : Nat, Nat.gcd a b * Nat.gcd a b ∣ (a * a + 3 * a * b + b * b)"},
		{"gcd_pow_cube", "∀ a b : Nat, Nat.gcd a b ^ 3 ∣ a ^ 3 + 2 * a * a * b + b ^ 3"},
		{"gcd_pow_sq_mixed_deg", "∀ a b : Nat, (Nat.gcd a b) ^ 2 ∣ a ^ 4 + a * b + 5 * b ^ 2"},
		{"gcd_pow_swapped_gcd", "∀ a b : Nat, Nat.gcd a b * Nat.gcd b a ∣ a ^ 2 + 7 * a * b + b ^ 2"},
		{"gcd_pow_extra_var_deg4", "∀ a b c : Nat, Nat.gcd a b ^ 4 ∣ c * a ^ 6 + 3 * a ^ 4 * b ^ 2 + b ^ 4"},
		{"gcd_pow_const_factor", "∀ a b : Nat, 2 * Nat.gcd a b ^ 2 ∣ 2 * a * a + 4 * a * b + 6 * b * b"},
		{"gcd_pow_same_var", "∀ a : Nat, Nat.gcd a a ^ 2 ∣ a ^ 3 + a * a"},
		{"gcd_pow_zero_rhs", "∀ a b : Nat, Nat.gcd a b ^ 2 ∣ 0"},

		// Engine 3: General Prime k-th Root Irrationality / Infinite Descent
		{"prime_sqrt_pow", "∀ p a b : Nat, NoetherPrime p → a ^ 2 = p * b ^ 2 → a = 0 ∧ b = 0"},
		{"prime_sqrt_expanded", "∀ p a b : Nat, NoetherPrime p → a * a = p * (b * b) → a = 0 ∧ b = 0"},
		{"prime_cbrt_f30", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0"},
		{"prime_cbrt_expanded_flipped", "∀ a b p : Nat, p * (b * b * b) = a * a * a → NoetherPrime p → b = 0 ∧ a = 0"},
		{"prime_fourth_root", "∀ p a b : Nat, NoetherPrime p → a ^ 4 = p * b ^ 4 → a = 0 ∧ b = 0"},
		{"prime_fifth_root_r2", "∀ p a b : Nat, NoetherPrime p → a ^ 5 = p ^ 2 * b ^ 5 → a = 0 ∧ b = 0"},
		{"prime_cbrt_r2", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p ^ 2 * b ^ 3 → a = 0 ∧ b = 0"},
		{"prime_interleaved_binders", "∀ p : Nat, NoetherPrime p → ∀ a b : Nat, a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0"},
		{"prime_conj_hyp_reordered", "∀ b p a : Nat, NoetherPrime p ∧ b ^ 4 * p ^ 3 = a ^ 4 → a = 0 ∧ b = 0"},
		{"prime_single_conjunct_a0", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → a = 0"},
		{"prime_contrapositive_neq", "∀ p a b : Nat, NoetherPrime p → 0 < b → a ^ 3 ≠ p * b ^ 3"},
		{"prime_var_hygiene_collision", "∀ _d _x _y : Nat, NoetherPrime _d → _x ^ 3 = _d * _y ^ 3 → _x = 0 ∧ _y = 0"},
		{"concrete_cbrt2", "∀ a b : Nat, a ^ 3 = 2 * b ^ 3 → a = 0 ∧ b = 0"},
		{"concrete_sqrt6", "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a = 0 ∧ b = 0"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeGCDDescentProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeGCDDescentProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "hard_primes_gcd",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), gcdDescentSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynthesized proof:\n%s", out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
		})
	}
}

func TestGCDDescentSynthesizerRejectsFalseClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		{"false_gcd_2n_4n_eq1", "∀ n : Nat, Nat.gcd (2 * n) (4 * n) = 1"},
		{"false_gcd_2n_4n_eq2", "∀ n : Nat, Nat.gcd (2 * n) (4 * n) = 2"},
		{"false_gcd_2n1_2n4_eq1", "∀ n : Nat, Nat.gcd (2 * n + 1) (2 * n + 4) = 1"},
		{"false_gcd_4n2_6n4_eq4", "∀ n : Nat, Nat.gcd (4 * n + 2) (6 * n + 4) = 4"},
		{"false_gcd_2var_det2", "∀ a b : Nat, Nat.gcd (2 * a) b = Nat.gcd a b"},
		{"false_gcd_pow_deg_lt_k", "∀ a b : Nat, Nat.gcd a b ^ 2 ∣ a * a + a"},
		{"false_gcd_pow_const_term", "∀ a b : Nat, Nat.gcd a b ^ 2 ∣ a * a + b * b + 1"},
		{"false_gcd_pow_cube_quad", "∀ a b : Nat, Nat.gcd a b ^ 3 ∣ a * a + a * b + b * b"},
		{"false_gcd_pow_bad_const_coeff", "∀ a b : Nat, 2 * Nat.gcd a b ^ 2 ∣ a * a + b * b"},
		{"false_prime_r_eq_k_sq", "∀ p a b : Nat, NoetherPrime p → a ^ 2 = p ^ 2 * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_prime_r_eq_k_cube", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p ^ 3 * b ^ 3 → a = 0 ∧ b = 0"},
		{"false_prime_r_gt_k", "∀ p a b : Nat, NoetherPrime p → a ^ 2 = p ^ 3 * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_prime_r_eq_0", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = b ^ 3 → a = 0 ∧ b = 0"},
		{"false_prime_k_eq_1", "∀ p a b : Nat, NoetherPrime p → a = p * b → a = 0 ∧ b = 0"},
		{"false_prime_missing_primality", "∀ p a b : Nat, a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0"},
		{"false_prime_mismatched_exp", "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_prime_contrapositive_no_pos", "∀ p a b : Nat, NoetherPrime p → a ^ 3 ≠ p * b ^ 3"},
		{"false_concrete_sq_4", "∀ a b : Nat, a ^ 2 = 4 * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_concrete_cube_8", "∀ a b : Nat, a ^ 3 = 8 * b ^ 3 → a = 0 ∧ b = 0"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeGCDDescentProof(tc.stmt); ok {
				t.Fatalf("SynthesizeGCDDescentProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

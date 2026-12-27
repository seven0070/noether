package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
	"time"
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

		// Stair 35 false claims for Engines 4, 5, 6
		{"false_coprime_2a_plus_b_prod", "∀ a b : Nat, Nat.gcd a b = 1 → Nat.gcd (2 * a + b) (a * b) = 1"},
		{"false_coprime_2a_2b_prod", "∀ a b : Nat, Nat.gcd a b = 1 → Nat.gcd (2 * a + 2 * b) (a * b) = 1"},
		{"false_coprime_missing_hyp", "∀ a b : Nat, Nat.gcd (a + b) (a * b) = 1"},
		{"false_gcd_factor_6d2", "∀ (a b : Nat), a > 0 → b > 0 → a ≠ b → a * a + b * b ≥ 6 * (Nat.gcd a b) * (Nat.gcd a b)"},
		{"false_gcd_factor_missing_ne", "∀ (a b : Nat), a > 0 → b > 0 → a * a + b * b ≥ 5 * (Nat.gcd a b) * (Nat.gcd a b)"},
		{"false_gcd_factor_missing_pos", "∀ (a b : Nat), a ≠ b → a * a + b * b ≥ 5 * (Nat.gcd a b) * (Nat.gcd a b)"},
		{"false_exp_align_bad_const", "∀ (p : Nat), p ≥ 2 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (3 ^ (p - 1) - 1) → p ∣ (6 ^ (p - 1) - 1) → p ∣ (6 * (2 ^ (p - 2) + 3 ^ (p - 2) + 6 ^ (p - 2)) - 7)"},
		{"false_exp_align_missing_ge2", "∀ (p : Nat), p ∣ (2 ^ (p - 1) - 1) → p ∣ (3 ^ (p - 1) - 1) → p ∣ (6 ^ (p - 1) - 1) → p ∣ (6 * (2 ^ (p - 2) + 3 ^ (p - 2) + 6 ^ (p - 2)) - 6)"},
		{"false_exp_align_bad_lcm", "∀ (p : Nat), p ≥ 2 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (5 ^ (p - 1) - 1) → p ∣ (6 * (2 ^ (p - 2) + 5 ^ (p - 2)) - 6)"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeGCDDescentProof(tc.stmt); ok {
				t.Fatalf("SynthesizeGCDDescentProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

func TestGCDDescentSynthesizerStair35EnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// Engine 4: Coprime Invariance
		{"s35_coprime_sum_prod", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (a + b) (a * b) = 1"},
		{"s35_coprime_sum_prod_extra_hyps", "∀ (a b : Nat), Nat.gcd a b = 1 → a > 0 → b > 0 → a ≠ b → Nat.gcd (a + b) (a * b) = 1"},
		{"s35_coprime_sum_left", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (a + b) a = 1"},
		{"s35_coprime_sum_right", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (a + b) b = 1"},
		{"s35_coprime_pred_form", "∀ (a b : Nat), Nat.Coprime a b → Nat.Coprime (a + b) (a * b)"},
		{"s35_coprime_powers_sum_prod", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd ((a + b) ^ 2) (a ^ 3 * b ^ 2) = 1"},
		{"s35_coprime_sum_sq_prod", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (a ^ 2 + b ^ 2) (a * b) = 1"},
		{"s35_coprime_quad_trinomial_prod", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (a ^ 2 + a * b + b ^ 2) (a * b) = 1"},
		{"s35_coprime_unimodular", "∀ (a b : Nat), Nat.gcd a b = 1 → Nat.gcd (2 * a + b) (a + b) = 1"},

		// Engine 5: General d = Nat.gcd a b Factoring
		{"s35_gcd_distinct_pos_5d2", "∀ (a b : Nat), a > 0 → b > 0 → a ≠ b → a * a + b * b ≥ 5 * (Nat.gcd a b) * (Nat.gcd a b)"},
		{"s35_gcd_distinct_pos_trinomial_7d2", "∀ (a b : Nat), a > 0 → b > 0 → a ≠ b → a ^ 2 + a * b + b ^ 2 ≥ 7 * (Nat.gcd a b) ^ 2"},
		{"s35_gcd_distinct_pos_cubes_9d3", "∀ (a b : Nat), a > 0 → b > 0 → a ≠ b → a ^ 3 + b ^ 3 ≥ 9 * (Nat.gcd a b) ^ 3"},
		{"s35_gcd_distinct_pos_prod_2d2", "∀ (a b : Nat), a > 0 → b > 0 → a ≠ b → a * b ≥ 2 * (Nat.gcd a b) ^ 2"},
		{"s35_gcd_pos_sum_sq_2d2", "∀ (a b : Nat), a > 0 → b > 0 → a ^ 2 + b ^ 2 ≥ 2 * (Nat.gcd a b) ^ 2"},
		{"s35_gcd_swapped_order", "∀ (x y : Nat), x > 0 → y > 0 → y ≠ x → 5 * (Nat.gcd y x) ^ 2 ≤ x ^ 2 + y ^ 2"},

		// Engine 6: Abstract Exponent-Alignment Linear-Combination Divisibility
		{"s35_imosl_2005_n1_six", "∀ (p : Nat), p ≥ 2 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (3 ^ (p - 1) - 1) → p ∣ (6 ^ (p - 1) - 1) → p ∣ (6 * (2 ^ (p - 2) + 3 ^ (p - 2) + 6 ^ (p - 2)) - 6)"},
		{"s35_exp_align_egypt_2_5_10", "∀ (p : Nat), p ≥ 2 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (5 ^ (p - 1) - 1) → p ∣ (10 ^ (p - 1) - 1) → p ∣ (10 * (2 ^ (p - 2) + 5 ^ (p - 2) + 10 ^ (p - 2)) - 8)"},
		{"s35_exp_align_egypt_2_3_7_42", "∀ (p : Nat), p ≥ 2 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (3 ^ (p - 1) - 1) → p ∣ (7 ^ (p - 1) - 1) → p ∣ (42 ^ (p - 1) - 1) → p ∣ (42 * (2 ^ (p - 2) + 3 ^ (p - 2) + 7 ^ (p - 2) + 42 ^ (p - 2)) - 42)"},
		{"s35_exp_align_delta2_shift3", "∀ (p : Nat), p ≥ 3 → p ∣ (2 ^ (p - 1) - 1) → p ∣ (3 ^ (p - 1) - 1) → p ∣ (6 ^ (p - 1) - 1) → p ∣ (36 * (2 ^ (p - 3) + 3 ^ (p - 3) + 6 ^ (p - 3)) - 14)"},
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
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynth:\n%s", out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms: %s", out.Axioms)
			}
		})
	}
}

func TestGcdDescentStair37IntIdealAndFermatZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{"s37_int_gcd_signed_lincomb", "∀ (a b s t : Int), (Int.ofNat (Int.gcd a b)) ∣ (a * s - b * t)"},
		{"s37_unseen_int_gcd_poly_ideal", "∀ (x y u v : Int), (Int.ofNat (Int.gcd x y)) ∣ (3 * x ^ 2 * u + 7 * y * v - 5 * x * y)"},
		{"s37_fermat_adj_base2", "∀ (m : Nat), Nat.gcd (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ (m + 1)) + 1) = 1"},
		{"s37_unseen_fermat_gap2_base2", "∀ (m : Nat), Nat.gcd (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ (m + 2)) + 1) = 1"},
		{"s37_unseen_fermat_adj_base4", "∀ (m : Nat), Nat.gcd (4 ^ (2 ^ m) + 1) (4 ^ (2 ^ (m + 1)) + 1) = 1"},
		{"s37_unseen_fermat_odd_base3", "∀ (m : Nat), Nat.gcd (3 ^ (2 ^ m) + 1) (3 ^ (2 ^ (m + 1)) + 1) = 2"},
		{"s37_unseen_fermat_any_lt_base2", "∀ (m n : Nat), m < n → Nat.gcd (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) = 1"},
		{"s37_coprime_sqsum_prod_parity", "∀ (u v : Nat), Nat.gcd u v = 1 → u % 2 ≠ v % 2 → Nat.gcd (u * u + v * v) (u * v) = 1"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeGCDDescentProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeGCDDescentProof to prove %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed: %v\n%s", err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "number_theory",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), gcdDescentSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED, got %+v\nsynth:\n%s", out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms: %s", out.Axioms)
			}
		})
	}

	traps := []string{
		"∀ (a b s : Int), (Int.ofNat (Int.gcd a b)) ∣ (a * s + 1)",
		"∀ (m : Nat), Nat.gcd (3 ^ (2 ^ m) + 1) (3 ^ (2 ^ (m + 1)) + 1) = 1",
		"∀ (m : Nat), Nat.gcd (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ m) + 1) = 1",
	}
	for _, stmt := range traps {
		if synth, ok := SynthesizeGCDDescentProof(stmt); ok {
			t.Errorf("must reject false claim %q, got:\n%s", stmt, synth)
		}
	}
}

func TestGcdDescentWave2Stair38(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "w2_sophie_germain_c1",
			stmt: "∀ (x y : Int),\n  x ^ 4 + 4 * y ^ 4 = ((x - y) ^ 2 + y ^ 2) * ((x + y) ^ 2 + y ^ 2) ∧\n  (y ≠ 0 → ¬ (x * x = 1 ∧ y * y = 1) →\n    (x - y) ^ 2 + y ^ 2 > 1 ∧ (x + y) ^ 2 + y ^ 2 > 1)",
		},
		{
			name: "w2_sophie_germain_c2",
			stmt: "∀ (x y : Int),\n  x ^ 4 + 64 * y ^ 4 = ((x - 2 * y) ^ 2 + (2 * y) ^ 2) * ((x + 2 * y) ^ 2 + (2 * y) ^ 2) ∧\n  (y ≠ 0 → ¬ (x * x = 4 ∧ y * y = 1) →\n    (x - 2 * y) ^ 2 + (2 * y) ^ 2 > 1 ∧ (x + 2 * y) ^ 2 + (2 * y) ^ 2 > 1)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeGCDDescentProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeGCDDescentProof to prove %s", tc.name)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "number_theory",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), gcdDescentSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored for %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
		})
	}
}

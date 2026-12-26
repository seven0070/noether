package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// inductSynthTestProposer wraps SynthesizeInductionProof as a zero-AI LeanProposer
// for live Lean 4 kernel verification via ProveConjectureLoop.
type inductSynthTestProposer struct{}

func (inductSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeInductionProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeInductionProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestInductionSynthesizerProvesDiverseTheoremsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// Category 1: Threshold & unconditional exponential-vs-polynomial inequalities
		{"ind_pow2_gt_sq_ge5", "∀ n : Nat, 5 ≤ n → n * n < 2 ^ n"},
		{"ind_pow2_gt_cube_ge10", "∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n"},
		{"ind_pow2_gt_n_uncond", "∀ n : Nat, n < 2 ^ n"},
		{"ind_pow2_ge1_uncond", "∀ n : Nat, 1 ≤ 2 ^ n"},
		{"ind_lin_le_shift_pow2", "∀ n : Nat, 2 * n + 1 ≤ 2 ^ (n + 1)"},
		{"ind_sq_lt_shift_pow2_peel", "∀ n : Nat, n * n < 2 ^ (n + 3)"},
		{"ind_unseen_deg2_vs_pow3_f30", "∀ n : Nat, 3 ≤ n → n * n + 3 * n + 1 < 3 ^ n"},
		{"ind_unseen_deg2_vs_pow3_ge4", "∀ n : Nat, 4 ≤ n → 2 * n * n + 3 * n + 1 < 3 ^ n"},
		{"ind_unseen_deg3_vs_pow3", "∀ n : Nat, 4 ≤ n → n ^ 3 + n ≤ 3 ^ n"},
		{"ind_unseen_deg4_vs_pow3", "∀ n : Nat, 8 ≤ n → n ^ 4 < 3 ^ n"},
		{"ind_unseen_deg4_vs_pow2", "∀ n : Nat, 17 ≤ n → n ^ 4 < 2 ^ n"},
		{"ind_flipped_ge_gt_sq", "∀ n : Nat, n ≥ 5 → 2 ^ n > n ^ 2"},
		{"ind_strict_lt_hyp", "∀ n : Nat, 4 < n → n * n < 2 ^ n"},
		{"ind_var_collision_hygiene", "∀ _k : Nat, 5 ≤ _k → _k * _k < 2 ^ _k"},

		// Category 2: Parametric Bernoulli & power-monotonicity induction
		{"ind_bernoulli_linear", "∀ n x : Nat, 1 + n * x ≤ (1 + x) ^ n"},
		{"ind_bernoulli_commuted", "∀ n x : Nat, 1 + n * x ≤ (x + 1) ^ n"},
		{"ind_bernoulli_swapped_vars", "∀ x n : Nat, 1 + x * n ≤ (x + 1) ^ n"},
		{"ind_bernoulli_scaled_base", "∀ n x : Nat, 1 + 2 * n * x ≤ (1 + 2 * x) ^ n"},
		{"ind_bernoulli_quadratic", "∀ n x : Nat, 2 + 2 * n * x + n * (n - 1) * x * x ≤ 2 * (1 + x) ^ n"},
		{"ind_bernoulli_cubic", "∀ n x : Nat, 6 + 6 * n * x + 3 * n * (n - 1) * x * x + n * (n - 1) * (n - 2) * x ^ 3 ≤ 6 * (1 + x) ^ n"},
		{"ind_bernoulli_one_le", "∀ n x : Nat, 1 ≤ (1 + x) ^ n"},
		{"ind_pow_base_mono_le", "∀ n a b : Nat, a ≤ b → a ^ n ≤ b ^ n"},
		{"ind_pow_base_mono_lt", "∀ n a b : Nat, a < b → 1 ≤ n → a ^ n < b ^ n"},
		{"ind_pow_base_mono_lt_conj", "∀ n a b : Nat, a < b ∧ 0 < n → a ^ n < b ^ n"},
		{"ind_pow_base_mono_lt_ne0", "∀ n a b : Nat, a < b → n ≠ 0 → a ^ n < b ^ n"},
		{"ind_pow_ge1_var", "∀ n a : Nat, 1 ≤ a → 1 ≤ a ^ n"},
		{"ind_pow_ge1_const1", "∀ n : Nat, 1 ≤ 1 ^ n"},
		{"ind_pow_ge1_const5", "∀ n : Nat, 1 ≤ 5 ^ n"},
		{"ind_pow_exp_mono_le", "∀ a m n : Nat, 1 ≤ a → m ≤ n → a ^ m ≤ a ^ n"},
		{"ind_pow_exp_mono_lt", "∀ a m n : Nat, 2 ≤ a → m < n → a ^ m < a ^ n"},
		{"ind_const_exp_vs_exp", "∀ n : Nat, 4 ≤ n → 5 * 2 ^ n < 3 ^ n"},
		{"ind_param_base_lift_sq", "∀ n a : Nat, 2 ≤ a → 5 ≤ n → n * n < a ^ n"},

		// Category 3: Factorial (`noetherFact`) threshold & recursive-growth inequalities
		{"ind_fact_gt_pow2_ge4", "∀ n : Nat, 4 ≤ n → 2 ^ n < noetherFact n"},
		{"ind_fact_ge1", "∀ n : Nat, 1 ≤ noetherFact n"},
		{"ind_fact_pos", "∀ n : Nat, 0 < noetherFact n"},
		{"ind_fact_ge_n", "∀ n : Nat, n ≤ noetherFact n"},
		{"ind_fact_gt_pow3_ge7", "∀ n : Nat, 7 ≤ n → 3 ^ n < noetherFact n"},
		{"ind_fact_gt_pow4_ge9", "∀ n : Nat, 9 ≤ n → 4 ^ n < noetherFact n"},
		{"ind_fact_gt_sq_ge4", "∀ n : Nat, 4 ≤ n → n * n < noetherFact n"},
		{"ind_fact_gt_cube_ge6", "∀ n : Nat, 6 ≤ n → n ^ 3 < noetherFact n"},
		{"ind_fact_peel_scaled_pow3", "∀ n : Nat, 3 ^ n < 10 * noetherFact n"},
		{"ind_fact_mono", "∀ m n : Nat, m ≤ n → noetherFact m ≤ noetherFact n"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeInductionProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeInductionProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "induction",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), inductSynthTestProposer{}, leanBin, t.TempDir())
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

func TestInductionSynthesizerRejectsFalseThresholdAndInvalidClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		{"false_sq_lt_pow2_ge4", "∀ n : Nat, 4 ≤ n → n * n < 2 ^ n"},
		{"false_sq_lt_pow2_all", "∀ n : Nat, n * n < 2 ^ n"},
		{"false_pow2_lt_fact_ge3", "∀ n : Nat, 3 ≤ n → 2 ^ n < noetherFact n"},
		{"false_pow3_lt_fact_ge6", "∀ n : Nat, 6 ≤ n → 3 ^ n < noetherFact n"},
		{"false_cube_lt_pow2_ge9", "∀ n : Nat, 9 ≤ n → n ^ 3 < 2 ^ n"},
		{"false_deg2_vs_pow3_ge3", "∀ n : Nat, 3 ≤ n → 2 * n * n + 3 * n + 1 < 3 ^ n"},
		{"false_deg4_lt_pow2_ge16", "∀ n : Nat, 16 ≤ n → n ^ 4 < 2 ^ n"},
		{"false_deg4_lt_pow3_ge7", "∀ n : Nat, 7 ≤ n → n ^ 4 < 3 ^ n"},
		{"false_pow_lt_missing_n_ge1", "∀ n a b : Nat, a < b → a ^ n < b ^ n"},
		{"false_pow_ge1_missing_a_ge1", "∀ n a : Nat, 1 ≤ a ^ n"},
		{"false_zero_pow_ge1", "∀ n : Nat, 1 ≤ 0 ^ n"},
		{"false_exp_mono_lt_a_ge1", "∀ a m n : Nat, 1 ≤ a → m < n → a ^ m < a ^ n"},
		{"false_const_exp_vs_exp_ge3", "∀ n : Nat, 3 ≤ n → 5 * 2 ^ n < 3 ^ n"},
		{"false_bernoulli_2nx", "∀ n x : Nat, 1 + 2 * n * x ≤ (1 + x) ^ n"},
		{"false_bernoulli_strict_at0", "∀ n x : Nat, 1 + n * x < (1 + x) ^ n"},
		{"false_sq_lt_fact_ge2", "∀ n : Nat, 2 ≤ n → n * n < noetherFact n"},
		{"non_inductive_am_gm", "∀ a b : Nat, 2 * a * b ≤ a * a + b * b"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeInductionProof(tc.stmt); ok {
				t.Fatalf("SynthesizeInductionProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

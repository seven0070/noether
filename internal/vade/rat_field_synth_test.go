package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// ratFieldSynthTestProposer wraps SynthesizeRatFieldProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type ratFieldSynthTestProposer struct{}

func (ratFieldSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeRatFieldProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeRatFieldProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestRatFieldSynthesizerProvesIdentitiesAndInequalitiesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// ====================================================================
		// Engine Q1: Exact Rational Field Identities (LHS = RHS over Rat)
		// ====================================================================
		{
			name: "rf_q1_reciprocal_sum",
			stmt: "∀ a b : Rat, a ≠ 0 → b ≠ 0 → 1 / a + 1 / b = (a + b) / (a * b)",
		},
		{
			name: "rf_q1_partial_fractions_factors",
			stmt: "∀ (a b : Rat), a - b ≠ 0 → a + b ≠ 0 → 1 / (a - b) - 1 / (a + b) = 2 * b / (a ^ 2 - b ^ 2)",
		},
		{
			name: "rf_q1_partial_fractions_diffsq_hyp",
			stmt: "∀ (a b : Rat), a ^ 2 - b ^ 2 ≠ 0 → 1 / (a - b) - 1 / (a + b) = 2 * b / (a ^ 2 - b ^ 2)",
		},
		{
			name: "rf_q1_x_plus_inv_sq",
			stmt: "∀ x : Rat, x ≠ 0 → (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2",
		},
		{
			name: "rf_q1_parallel_resistors_nested",
			stmt: "∀ u v : Rat, 0 < u → 0 < v → 1 / (1 / u + 1 / v) = u * v / (u + v)",
		},
		{
			name: "rf_q1_mat2x2_det_inv_diag",
			stmt: "∀ (a b c d : Rat), a * d - b * c ≠ 0 → a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) = 1",
		},
		{
			name: "rf_q1_mat2x2_det_inv_offdiag",
			stmt: "∀ (a b c d : Rat), a * d - b * c ≠ 0 → a * (-b / (a * d - b * c)) + b * (a / (a * d - b * c)) = 0",
		},
		{
			name: "rf_q1_weighted_partition_unity",
			stmt: "∀ (p q w1 w2 : Rat), 0 < w1 ∧ 0 < w2 → (w1 * p + w2 * q) / (w1 + w2) - p = w2 * (q - p) / (w1 + w2)",
		},
		{
			name: "rf_q1_cond_sum_eq1_recip",
			stmt: "∀ u v : Rat, u ≠ 0 → v ≠ 0 → u + v = 1 → 1 / u + 1 / v = 1 / (u * v)",
		},
		{
			name: "rf_q1_recip_diff",
			stmt: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → 1 / a - 1 / b = (b - a) / (a * b)",
		},
		{
			name: "rf_q1_harmonic_recip_id",
			stmt: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → a + b ≠ 0 → 1 / (2 * a * b / (a + b)) = (1 / a + 1 / b) / 2",
		},

		// ====================================================================
		// Engine Q2: Fractional Olympiad Inequalities over Rat
		// ====================================================================
		{
			name: "rf_q2_amgm_2var_frac",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 2 ≤ a / b + b / a",
		},
		{
			name: "rf_q2_hm_am_2var",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 2 * a * b / (a + b) ≤ (a + b) / 2",
		},
		{
			name: "rf_q2_am_hm_2var_ge4",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → (a + b) * (1 / a + 1 / b) ≥ 4",
		},
		{
			name: "rf_q2_titu_2var_signed",
			stmt: "∀ (a b x y : Rat), 0 < x → 0 < y → (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
		},
		{
			name: "rf_q2_titu_3var_signed",
			stmt: "∀ (a b c x y z : Rat), 0 < x → 0 < y → 0 < z → (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z",
		},
		{
			name: "rf_q2_titu_4var_signed",
			stmt: "∀ (a b c d w x y z : Rat), 0 < w → 0 < x → 0 < y → 0 < z → (a + b + c + d) ^ 2 / (w + x + y + z) ≤ a ^ 2 / w + b ^ 2 / x + c ^ 2 / y + d ^ 2 / z",
		},
		{
			name: "rf_q2_titu_3var_weighted_unseen",
			stmt: "∀ (u v w p q r : Rat), 0 < p ∧ 0 < q ∧ 0 < r → (u + 2 * v + 3 * w) ^ 2 / (p + 4 * q + 9 * r) ≤ u ^ 2 / p + v ^ 2 / q + w ^ 2 / r",
		},
		{
			name: "rf_q2_inhomog_mixed_signed_pos",
			stmt: "∀ (a b x y : Rat), 0 < x → 0 < y → 2 * (a + b) ≤ a ^ 2 / x + b ^ 2 / y + x + y",
		},
		{
			name: "rf_q2_nesbitt_true_frac",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → (3 : Rat) / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
		},
		{
			name: "rf_q2_nesbitt_alpha_conj_ge",
			stmt: "∀ (p q r : Rat), p > 0 ∧ q > 0 ∧ r > 0 → p / (q + r) + q / (r + p) + r / (p + q) ≥ (3 : Rat) / 2",
		},
		{
			name: "rf_q2_cyclic_3var_amgm",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → 3 ≤ a / b + b / c + c / a",
		},
		{
			name: "rf_q2_am_hm_3var",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c)",
		},
		{
			name: "rf_q2_cyclic_4var_amgm",
			stmt: "∀ a b c d : Rat, 0 < a → 0 < b → 0 < c → 0 < d → 4 ≤ a / b + b / c + c / d + d / a",
		},
		{
			name: "rf_q2_cyclic_4var_reordered_alpha",
			stmt: "∀ (p r q s : Rat), 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s → p / q + q / r + r / s + s / p ≥ 4",
		},
		{
			name: "rf_q2_am_hm_4var",
			stmt: "∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → 16 ≤ (a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d)",
		},
		{
			name: "rf_q2_homog_eq_sum1_amhm3",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 9 ≤ 1 / a + 1 / b + 1 / c",
		},
		{
			name: "rf_q2_strict_frac_lt",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 1 < a / b + b / a",
		},
		{
			name: "rf_q2_asym_2var_weighted_amgm",
			stmt: "∀ u v : Rat, 0 < u → 0 < v → 3 ≤ 2 * u / v + v ^ 2 / u ^ 2",
		},
		{
			name: "rf_q2_postfix_inv_amgm",
			stmt: "∀ t : Rat, 0 < t → 2 ≤ t + t⁻¹",
		},
		{
			name: "rf_q2_hygiene_var_collision",
			stmt: "∀ (_h0 _P _d : Rat), 0 < _h0 → 0 < _P → 0 < _d → 3 ≤ _h0 / _P + _P / _d + _d / _h0",
		},
		{
			name: "rf_q2_const_frac_lower_bound",
			stmt: "∀ a b : Rat, (1 : Rat) / 2 ≤ a → (1 : Rat) / 2 ≤ b → 2 ≤ a / b + b / a",
		},
		{
			name: "rf_q2_titu_3var_scaled_half",
			stmt: "∀ (a b c x y z : Rat), 0 < x → 0 < y → 0 < z → (a + b + c) ^ 2 / (2 * (x + y + z)) ≤ (a ^ 2 / x + b ^ 2 / y + c ^ 2 / z) / 2",
		},
		{
			name: "rf_q2_monomial_grouped_quartic_weighted_sos",
			stmt: "∀ (a b c x y : Rat), 0 < x → 0 < y → 2 * a ^ 2 * b ^ 2 / x + 2 * b ^ 2 * c ^ 2 / y ≤ (a ^ 4 + b ^ 4) / x + (b ^ 4 + c ^ 4) / y",
		},
		{
			name: "rf_q1_hygiene_lambda_capture_z",
			stmt: "∀ (_z a : Rat), _z ≠ 0 → a ≠ 0 → (1 / a + 1 / a) + _z = 2 / a + _z",
		},
		{
			name: "rf_q1_hygiene_shadow_hz_hm",
			stmt: "∀ (_hz _hm : Rat), _hz ^ 2 - _hm ^ 2 ≠ 0 → 1 / (_hz - _hm) - 1 / (_hz + _hm) = 2 * _hm / (_hz ^ 2 - _hm ^ 2)",
		},
		{
			name: "rf_q2_hygiene_shadow_z_hm_heq_homog",
			stmt: "∀ (_z _hm _heq : Rat), 0 < _z → 0 < _hm → 0 < _heq → _z + _hm + _heq = 1 → (9 : Rat) / 2 ≤ (1 / _z + 1 / _hm + 1 / _heq) / 2",
		},
		{
			name: "rf_q2_hygiene_shadow_hid_hm_hinv_z_scaled",
			stmt: "∀ (_hid _hm _hinv _z : Rat), 0 < _hinv → 0 < _z → (_hid + _hm) ^ 2 / (2 * (_hinv + _z)) ≤ (_hid ^ 2 / _hinv + _hm ^ 2 / _z) / 2",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeRatFieldProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeRatFieldProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "rat_field",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), ratFieldSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynthesized proof:\n%s", out, synth)
			}
			for _, bad := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
				if strings.Contains(out.Axioms, bad) {
					t.Fatalf("proof depended on forbidden axiom %q: %s", bad, out.Axioms)
				}
			}
		})
	}
}

func TestRatFieldSynthesizerRejectsFalseAndUnsafeClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		{
			name: "amgm_missing_positivity",
			stmt: "∀ a b : Rat, 2 ≤ a / b + b / a",
		},
		{
			name: "amgm_missing_one_positivity",
			stmt: "∀ a b : Rat, 0 < a → 2 ≤ a / b + b / a",
		},
		{
			name: "amgm_only_nonneg_allows_zero_denom",
			stmt: "∀ a b : Rat, 0 ≤ a → 0 ≤ b → 2 ≤ a / b + b / a",
		},
		{
			name: "amgm_only_nonzero_allows_neg_ratio",
			stmt: "∀ a b : Rat, a ≠ 0 → b ≠ 0 → 2 ≤ a / b + b / a",
		},
		{
			name: "amgm_false_bound_3",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 3 ≤ a / b + b / a",
		},
		{
			name: "amgm_false_strict_bound_2",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 2 < a / b + b / a",
		},
		{
			name: "titu_2var_missing_positivity",
			stmt: "∀ (a b x y : Rat), (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
		},
		{
			name: "titu_2var_nonzero_not_positive",
			stmt: "∀ (a b x y : Rat), x ≠ 0 → y ≠ 0 → x + y ≠ 0 → (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
		},
		{
			name: "titu_3var_missing_z_pos",
			stmt: "∀ (a b c x y z : Rat), 0 < x → 0 < y → (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z",
		},
		{
			name: "nesbitt_false_bound_2",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
		},
		{
			name: "cyclic_3var_false_bound_4",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → 4 ≤ a / b + b / c + c / a",
		},
		{
			name: "cyclic_4var_false_bound_5",
			stmt: "∀ a b c d : Rat, 0 < a → 0 < b → 0 < c → 0 < d → 5 ≤ a / b + b / c + c / d + d / a",
		},
		{
			name: "recip_sum_missing_nonzero",
			stmt: "∀ a b : Rat, 1 / a + 1 / b = (a + b) / (a * b)",
		},
		{
			name: "recip_sum_false_sign",
			stmt: "∀ a b : Rat, a ≠ 0 → b ≠ 0 → 1 / a + 1 / b = (a - b) / (a * b)",
		},
		{
			name: "hm_am_unsafe_minus_denom",
			stmt: "∀ a b : Rat, 0 < a → 0 < b → 2 * a * b / (a - b) ≤ (a + b) / 2",
		},
		{
			name: "homog_eq_sum1_false_bound_10",
			stmt: "∀ a b c : Rat, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 10 ≤ 1 / a + 1 / b + 1 / c",
		},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeRatFieldProof(tc.stmt); ok {
				t.Fatalf("SynthesizeRatFieldProof MUST reject %q, but emitted:\n%s", tc.stmt, body)
			}
		})
	}
}

func TestRatFieldSynthesizerStair37GeneralUpgradesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "s37_shapiro_four_var_cyclic",
			stmt: "∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) ≥ 2",
		},
		{
			name: "s37_farey_mediant_strict_interval",
			stmt: "∀ (a b c d : Rat), 0 < b → 0 < d → a / b < c / d → (a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d)",
		},
		{
			name: "s37_unseen_farey_mediant_nonstrict",
			stmt: "∀ (a b c d : Rat), 0 < d → 0 < b → a / b ≤ c / d → (a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d)",
		},
		{
			name: "s37_imo1995_p2_unit_product",
			stmt: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → a * b * c = 1 → 1 / (a ^ 3 * (b + c)) + 1 / (b ^ 3 * (c + a)) + 1 / (c ^ 3 * (a + b)) ≥ (3 : Rat) / 2",
		},
		{
			name: "s37_unseen_unit_product_direct_pos_deg",
			stmt: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → a * b * c = 1 → a ^ 2 / (b + c) + b ^ 2 / (c + a) + c ^ 2 / (a + b) ≥ (3 : Rat) / 2",
		},
		{
			name: "s37_telescoping_harmonic_sum_rec",
			stmt: "let rec rsum : Nat → Rat | 0 => 0 | n + 1 => rsum n + 1 / ((Rat.ofInt (Int.ofNat (n + 1))) * (Rat.ofInt (Int.ofNat (n + 2)))); ∀ (n : Nat), rsum n = (Rat.ofInt (Int.ofNat n)) / (Rat.ofInt (Int.ofNat (n + 1)))",
		},
		{
			name: "s37_unseen_telescoping_product_rec",
			stmt: "let rec rprod : Nat → Rat | 0 => 1 | n + 1 => rprod n * (1 + 1 / (Rat.ofInt (Int.ofNat (n + 1)))); ∀ (n : Nat), rprod n = Rat.ofInt (Int.ofNat (n + 1))",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeRatFieldProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeRatFieldProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "rational_field",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), ratFieldSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynthesized proof:\n%s", out, synth)
			}
			for _, bad := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
				if strings.Contains(out.Axioms, bad) {
					t.Fatalf("proof depended on forbidden axiom %q: %s", bad, out.Axioms)
				}
			}
		})
	}

	rejects := []struct {
		name string
		stmt string
	}{
		{"false_shapiro_bound_3", "∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) ≥ 3"},
		{"false_farey_conj_wrong_dir", "∀ (a b c d : Rat), 0 < b → 0 < d → a / b < c / d → (a / b < (a + c) / (b + d) ∧ c / d < (a + c) / (b + d))"},
		{"false_unit_product_bound_2", "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → a * b * c = 1 → 1 / (a ^ 3 * (b + c)) + 1 / (b ^ 3 * (c + a)) + 1 / (c ^ 3 * (a + b)) ≥ 2"},
		{"false_letrec_rat_wrong_denom", "let rec rsum : Nat → Rat | 0 => 0 | n + 1 => rsum n + 1 / ((Rat.ofInt (Int.ofNat (n + 1))) * (Rat.ofInt (Int.ofNat (n + 2)))); ∀ (n : Nat), rsum n = (Rat.ofInt (Int.ofNat n)) / (Rat.ofInt (Int.ofNat (n + 2)))"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeRatFieldProof(tc.stmt); ok {
				t.Fatalf("SynthesizeRatFieldProof MUST reject %q, but emitted:\n%s", tc.stmt, body)
			}
		})
	}
}

func TestRatFieldStair38Wave2(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			"signed_four_term_quartic_rat",
			"∀ (w x y z : Rat), w ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≥ 4 * w * x * y * z",
		},
		{
			"cyclic_5var_engel_rat",
			"∀ (a b c d e : Rat), 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + d) + d ^ 2 / (d + e) + e ^ 2 / (e + a) ≥ (a + b + c + d + e) / 2",
		},
		{
			"const_weighted_engel_rat",
			"∀ (w1 w2 w3 : Rat), 0 < w1 → 0 < w2 → 0 < w3 → (70 : Rat) ^ 2 / w1 + (21 : Rat) ^ 2 / w2 + (15 : Rat) ^ 2 / w3 ≥ (106 : Rat) ^ 2 / (w1 + w2 + w3)",
		},
		{
			"simplex_4var_quartic_and_denom_split_rat",
			"∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → a + b + c + d = 4 → a / (1 + b ^ 2) + b / (1 + c ^ 2) + c / (1 + d ^ 2) + d / (1 + a ^ 2) ≥ 2 ∧ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 ≥ 4",
		},
		{
			"unit_prod_4var_sum_and_sq_rat",
			"∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → a * b * c * d = 1 → a + b + c + d ≥ 4 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≥ 4",
		},
		{
			"unit_prod_3var_cubic_denom_rat",
			"∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → a * b * c = 1 → 1 / (a ^ 3 + b ^ 3 + 1) + 1 / (b ^ 3 + c ^ 3 + 1) + 1 / (c ^ 3 + a ^ 3 + 1) ≤ 1",
		},
		{
			"box_cube_3var_cyclic_rat",
			"∀ (x y z : Rat), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ x * (1 - y) + y * (1 - z) + z * (1 - x) ∧ x * (1 - y) + y * (1 - z) + z * (1 - x) ≤ 1",
		},
		{
			"box_4var_signed_chsh_rat",
			"∀ (a0 a1 b0 b1 : Rat), -1 ≤ a0 → a0 ≤ 1 → -1 ≤ a1 → a1 ≤ 1 → -1 ≤ b0 → b0 ≤ 1 → -1 ≤ b1 → b1 ≤ 1 → -2 ≤ a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 ∧ a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 ≤ 2",
		},
		{
			"box_4var_cyclic_cap_two_rat",
			"∀ (a b c d : Rat), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → a * (1 - b) + b * (1 - c) + c * (1 - d) + d * (1 - a) ≤ 2",
		},
		{
			"piecewise_smooth_quad_lin_convexity_rat",
			"let huber := fun (t : Rat) =>\n  let a := if 0 ≤ t then t else -t\n  if a ≤ 1 then t * t else 2 * a - 1\n∀ (x y : Rat),\n  2 * huber ((x + y) / 2) ≤ huber x + huber y",
		},
		{
			"piecewise_smooth_quad_lin_convexity_single_line_rat",
			"let huber := fun (t : Rat) => (let a := if 0 ≤ t then t else -t; if a ≤ 1 then t * t else 2 * a - 1); ∀ (x y : Rat), 2 * huber ((x + y) / 2) ≤ huber x + huber y",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeRatFieldProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeRatFieldProof to prove %s", tc.name)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "rational_field",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), ratFieldSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
			for _, bad := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
				if strings.Contains(out.Axioms, bad) {
					t.Fatalf("forbidden axiom %q in %s: %s", bad, tc.name, out.Axioms)
				}
			}
		})
	}

	rejects := []string{
		"∀ (a b c d : Rat), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → a * (1 - b) + b * (1 - c) + c * (1 - d) + d * (1 - a) ≤ (3 : Rat) / 2",
		"let absR := fun (u : Rat) => if 0 ≤ u then u else -u\nlet maxR := fun (u v : Rat) => if u ≤ v then v else u\n∀ (x y z : Rat), maxR (absR (x + y + z)) (maxR (absR (x + y - z)) (absR (x - y + z))) = absR x + absR y + absR z",
	}
	for _, stmt := range rejects {
		if body, ok := SynthesizeRatFieldProof(stmt); ok {
			t.Fatalf("must reject false claim %q, got:\n%s", stmt, body)
		}
	}
}

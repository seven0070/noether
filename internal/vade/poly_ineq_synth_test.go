package vade

import (
	"context"
	"strings"
	"testing"
)

func TestAlgebraicSynthesizerProvesOlympiadAndUnseenTheoremsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// Engine 1: Linear GCD divisibility
		{"alg_gcd_linear_comb", "∀ a b k m : Nat, Nat.gcd a b ∣ (k * a + m * b)"},
		{"alg_gcd_unseen_triple", "∀ a b x y : Nat, Nat.gcd a b ∣ (2 * x * a + 3 * y * b + a)"},
		// Engine 2: Conditional Nat-sub polynomial identity
		{"alg_brahmagupta_nat", "∀ a b c d : Nat, (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d) + (if a * d ≥ b * c then (a * d - b * c) * (a * d - b * c) else (b * c - a * d) * (b * c - a * d))"},
		// Engine 3: Pure nonlinear polynomial identities over Int and Nat
		{"alg_unseen_cube_expand_nat", "∀ a b : Nat, (a + b) ^ 3 = a ^ 3 + 3 * a * a * b + 3 * a * b * b + b ^ 3"},
		{"alg_unseen_diff_cubes_int", "∀ a b : Int, (a - b) * (a * a + a * b + b * b) = a ^ 3 - b ^ 3"},
		// Engine 4A: Direct nonnegative cone over Nat
		{"alg_unseen_direct_cone_nat", "∀ a b : Nat, a * a + b * b ≤ (a + b) * (a + b)"},
		// Engine 4B: Symmetric Gap-Cone over Nat (2-var & 3-var Muirhead / AM-GM / Schur)
		{"alg_cubic_ineq_nat", "∀ a b : Nat, a * a * b + a * b * b ≤ a * a * a + b * b * b"},
		{"alg_3var_am_gm_nat", "∀ a b c : Nat, 3 * a * b * c ≤ a * a * a + b * b * b + c * c * c"},
		{"alg_schur_deg1_nat", "∀ a b c : Nat, a * a * (b + c) + b * b * (c + a) + c * c * (a + b) ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c"},
		{"alg_unseen_quartic_2var_nat", "∀ a b : Nat, a * a * a * b + a * b * b * b ≤ a ^ 4 + b ^ 4"},
		// Engine 4C / 5: Exact Rational Gram-SOS Bridge (non-symmetric & signed Int!)
		{"alg_int_cauchy_schwarz_2d", "∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)"},
		{"alg_unseen_int_posdef_quad", "∀ x y : Int, 2 * x * y ≤ 2 * x * x + y * y"},
		{"alg_unseen_nat_nonsym_sos", "∀ x y : Nat, 4 * x * y ≤ x * x + 4 * y * y"},
		// Stair 30 Upgrade 1: Cyclic 3-Variable Min-Anchor Cone (Nesbitt, direct & split asymmetric cyclic)
		{"alg_nesbitt_cleared_nat", "∀ a b c : Nat, 3 * (b + c) * (c + a) * (a + b) ≤ 2 * (a * (c + a) * (a + b) + b * (a + b) * (b + c) + c * (b + c) * (c + a))"},
		{"alg_cyclic_cubic_asym_nat", "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3"},
		{"alg_cyclic_direct_min_anchor_nat", "∀ a b c : Nat, 2 * a * b * c ≤ a * a * b + b * b * c + c * c * a"},
		{"alg_cyclic_quartic_asym_nat", "∀ a b c : Nat, a * b * c * (a + b + c) ≤ a ^ 3 * b + b ^ 3 * c + c ^ 3 * a"},
		// Stair 30 Upgrade 2: 4-Variable Symmetric Gap-Cone (sorting-network dispatch)
		{"alg_4var_am_gm_nat", "∀ a b c d : Nat, 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4"},
		{"alg_4var_sym_quad_nat", "∀ a b c d : Nat, 2 * (a * b + a * c + a * d + b * c + b * d + c * d) ≤ 3 * (a * a + b * b + c * c + d * d)"},
		{"alg_4var_power_mean_nat", "∀ a b c d : Nat, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)"},
		{"alg_4var_sym_deg5_nat", "∀ a b c d : Nat, a * b * c * d * (a + b + c + d) ≤ a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5"},
		// Stair 30 Upgrade 3: Positive- and Ordering-Hypothesis Guarded Polynomial Inequalities
		{"alg_hyp_pos_le1_nat", "∀ a b : Nat, 1 ≤ a → 1 ≤ b → a + b ≤ a * b + 1"},
		{"alg_hyp_pos_gt0_nat", "∀ a b : Nat, 0 < a → 0 < b → a + b ≤ a * b + 1"},
		{"alg_hyp_order_chebyshev_nat", "∀ a b c d : Nat, b ≤ a → d ≤ c → a * d + b * c ≤ a * c + b * d"},
		{"alg_hyp_order_conj_chain_nat", "∀ a b c : Nat, c ≤ b ∧ b ≤ a → a * c + b * b ≤ a * b + b * c"},
		{"alg_hyp_strict_conc_nat", "∀ a : Nat, 2 ≤ a → a < a * a"},
		// 6-var polynomial identity & 4-var signed Int SOS
		{"alg_lagrange_3d_int", "∀ a b c x y z : Int, (a * a + b * b + c * c) * (x * x + y * y + z * z) = (a * x + b * y + c * z) ^ 2 + (a * y - b * x) ^ 2 + (b * z - c * y) ^ 2 + (c * x - a * z) ^ 2"},
		{"alg_4var_sym_quad_int_sos", "∀ a b c d : Int, 2 * (a * b + a * c + a * d + b * c + b * d + c * d) ≤ 3 * (a * a + b * b + c * c + d * d)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeAlgebraicProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeAlgebraicProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "inequalities",
				MaxAttempts:        2,
				SkipCounterexample: true,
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

func TestAlgebraicSynthesizerRejectsFalseOrLinearClaims(t *testing.T) {
	rejects := []string{
		"∀ a b : Nat, a + b = b + a",                                                                     // deg 1 left to omega/escalation
		"∀ a b : Nat, a * a + b * b ≤ 2 * a * b",                                                         // false inequality
		"∀ a b c : Int, 3 * a * b * c ≤ a * a * a + b * b * b + c * c * c",                               // false for negative Int
		"∀ a b k : Nat, Nat.gcd a b ∣ (k * a + 1)",                                                       // false GCD divisibility
		"∀ a b c : Nat, a ^ 3 + b ^ 3 + c ^ 3 ≤ a * a * b + b * b * c + c * c * a",                       // false cyclic cubic
		"∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a * b * b + b * c * c + c * a * a",           // false asymmetric cyclic swap (2,1,0)
		"∀ a b c : Nat, 4 * a * b * c ≤ a * a * b + b * b * c + c * c * a",                               // false cyclic bound (a=b=c=1: 4 <= 3)
		"∀ a b c d : Nat, 5 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",                             // false 4-var AM-GM (a=b=c=d=1: 5 <= 4)
		"∀ a b c d : Nat, 4 * a * b * c * d + 1 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",                         // false off-by-one 4-var AM-GM (1,1,1,1)
		"∀ a b c d : Nat, a * a + b * b + c * c + d * d ≤ a * b + a * c + a * d + b * c + b * d + c * d", // false 4-var quad (1,0,0,0)
		"∀ a b : Nat, b ≤ a → a * a ≤ b * b",                                                             // false ordering-guarded inequality
		"∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b ≤ a + b",                                                     // false positivity-guarded inequality
		"∀ a b : Nat, b ≤ a → b ≤ a + 1",                                                                 // deg 1 guarded inequality left to omega
	}
	for _, stmt := range rejects {
		if body, ok := SynthesizeAlgebraicProof(stmt); ok {
			t.Fatalf("SynthesizeAlgebraicProof should NOT emit proof for %q, got:\n%s", stmt, body)
		}
	}
}

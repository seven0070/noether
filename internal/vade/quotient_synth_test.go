package vade

import (
	"context"
	"strings"
	"testing"
	"time"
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

func TestQuotientSynthesizerStair31EnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		stmt   string
		domain string
	}{
		// Engine 1: High-modulus & high-degree signed Int & Nat CRT divisibility
		{"f30_nt_poly_dvd240_int", "∀ n : Int, (240 : Int) ∣ n * (n ^ 4 - 1) * (n ^ 2 - 4)", "hard_number_theory"},
		{"f30_nt_fermat_dvd42_int", "∀ n : Int, (42 : Int) ∣ n ^ 7 - n", "hard_number_theory"},
		{"s31_int_dvd30_pow5", "∀ n : Int, (30 : Int) ∣ n ^ 5 - n", "number_theory"},
		{"s31_int_dvd120_poly5", "∀ n : Int, (120 : Int) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n", "number_theory"},
		{"s31_int_dvd6_nested_pow", "∀ n : Int, (6 : Int) ∣ (n + 1) ^ 3 - (n + 1)", "number_theory"},
		{"s31_int_mod42_eq0", "∀ n : Int, (n ^ 7 - n) % 42 = 0", "number_theory"},
		{"s31_nat_dvd6_consec3", "∀ n : Nat, 6 ∣ n * (n + 1) * (n + 2)", "number_theory"},

		// Engine 2: Multi-variable separable & DP-folded Diophantine mod-m obstructions (Int & Nat)
		{"f30_nt_three_cubes_mod9_int", "∀ a b c k : Int, a ^ 3 + b ^ 3 + c ^ 3 ≠ 9 * k + 4", "hard_number_theory"},
		{"s31_int_three_sq_mod8", "∀ a b c k : Int, a ^ 2 + b ^ 2 + c ^ 2 ≠ 8 * k + 7", "number_theory"},
		{"s31_int_three_cubes_const95", "∀ a b c : Int, a ^ 3 + b ^ 3 + c ^ 3 ≠ 9 * 10 + 5", "number_theory"},
		{"s31_int_four_pow4_mod16", "∀ a b c d k : Int, a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 ≠ 16 * k + 5", "number_theory"},
		{"s31_int_grouped_quad_mod4", "∀ a b k : Int, a ^ 2 + 2 * a + b ^ 2 ≠ 4 * k + 2", "number_theory"},
		{"s31_int_dp_fold_3sq_mod16", "∀ a b c k : Int, a ^ 2 + b ^ 2 + c ^ 2 ≠ 16 * k + 7", "number_theory"},
		{"s31_int_dp_fold_6pow4_mod16", "∀ a b c d e f k : Int, a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4 + f ^ 4 ≠ 16 * k + 9", "number_theory"},
		{"s31_nat_three_cubes_mod9", "∀ a b c k : Nat, a ^ 3 + b ^ 3 + c ^ 3 ≠ 9 * k + 4", "number_theory"},

		// Engine 3: General multi-variable prime-power lifts (p -> p^r, r >= 2, Nat & Int)
		{"f30_nt_three_fourth_lift625_nat", "∀ a b c : Nat, 5 ∣ a ^ 4 + b ^ 4 + c ^ 4 → 625 ∣ a ^ 4 + b ^ 4 + c ^ 4", "hard_number_theory"},
		{"s31_nat_lift_7_49_dvd", "∀ a b : Nat, 7 ∣ a ^ 2 + b ^ 2 → 49 ∣ a ^ 2 + b ^ 2", "number_theory"},
		{"s31_nat_lift_7_343_cubes", "∀ a b : Nat, 7 ∣ a ^ 3 + 2 * b ^ 3 → 343 ∣ a ^ 3 + 2 * b ^ 3", "number_theory"},
		{"s31_int_lift_5_625", "∀ a b c : Int, (5 : Int) ∣ a ^ 4 + b ^ 4 + c ^ 4 → (625 : Int) ∣ a ^ 4 + b ^ 4 + c ^ 4", "number_theory"},
		{"s31_int_lift_7_49", "∀ a b : Int, (7 : Int) ∣ a ^ 2 + b ^ 2 → (49 : Int) ∣ a ^ 2 + b ^ 2", "number_theory"},
		{"s31_nat_lift_nonsep_2_4", "∀ a b : Nat, 2 ∣ a ^ 2 + a * b + b ^ 2 → 4 ∣ a ^ 2 + a * b + b ^ 2", "number_theory"},

		// Engine 4: General prime-coprime CRT residue & divisibility engine (`NoetherPrime p`)
		{"f30_prime_pow4_mod240", "∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 4) % 240 = 1", "hard_primes_gcd"},
		{"s31_prime_sq_mod24", "∀ p : Nat, NoetherPrime p → 5 ≤ p → (p ^ 2) % 24 = 1", "primes"},
		{"s31_prime_sq_mod12", "∀ p : Nat, NoetherPrime p → 5 ≤ p → (p ^ 2) % 12 = 1", "primes"},
		{"s31_prime_pow6_mod504", "∀ p : Nat, NoetherPrime p → 11 ≤ p → (p ^ 6) % 504 = 1", "primes"},
		{"s31_prime_dvd240_sub1", "∀ p : Nat, NoetherPrime p → 7 ≤ p → 240 ∣ p ^ 4 - 1", "primes"},
		{"s31_prime_strict_lt_reordered", "∀ p : Nat, 5 < p → NoetherPrime p → (p ^ 4) % 240 = 1", "primes"},
		{"s31_prime_excluded_neq", "∀ p : Nat, NoetherPrime p → p ≠ 2 → p ≠ 3 → (p * p) % 24 = 1", "primes"},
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
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynth:\n%s", out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
		})
	}
}

func TestQuotientSynthesizerRejectsFalseClaimsCleanly(t *testing.T) {
	falseStmts := []string{
		// Baseline false claims
		"∀ n : Nat, (n ^ 4) % 4 = n % 4",
		"∀ a b : Nat, (a * a + b * b) % 4 ≠ 2",
		"∀ x y : Nat, x * x ≠ 2 * y * y + 1",
		"∀ a b c : Int, a * a + b * b = c * c → (7 : Int) ∣ a * b * c",
		"∀ a b : Nat, (a * a + b * b) % 5 = 0 → (a * a + b * b) % 25 = 0",

		// Stair 31 Engine 1 false divisibility
		"∀ n : Int, (8 : Int) ∣ n ^ 3 - n",
		"∀ n : Int, (n ^ 3 - n) % 8 = 0",
		"∀ n : Int, (240 : Int) ∣ n * (n ^ 4 - 1)",
		"∀ n : Int, (42 : Int) ∣ n ^ 5 - n",

		// Stair 31 Engine 2 false Diophantine obstructions
		"∀ a b c k : Int, a ^ 3 + b ^ 3 + c ^ 3 ≠ 9 * k + 3",
		"∀ a b c k : Int, a ^ 2 + b ^ 2 + c ^ 2 ≠ 8 * k + 6",
		"∀ a b c d k : Int, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 8 * k + 7",

		// Stair 31 Engine 3 false prime-power lifts
		"∀ a b c : Nat, 3 ∣ a ^ 2 + b ^ 2 + c ^ 2 → 9 ∣ a ^ 2 + b ^ 2 + c ^ 2",
		"∀ a b : Nat, 3 ∣ a ^ 3 + b ^ 3 → 27 ∣ a ^ 3 + b ^ 3",
		"∀ a b : Nat, 7 ∣ a ^ 2 + b ^ 2 → 343 ∣ a ^ 2 + b ^ 2",
		"∀ a b c : Nat, 5 ∣ a ^ 4 + b ^ 4 + c ^ 4 → 3125 ∣ a ^ 4 + b ^ 4 + c ^ 4",
		"∀ a b c : Int, (5 : Int) ∣ a ^ 4 + b ^ 4 + c ^ 4 → (3125 : Int) ∣ a ^ 4 + b ^ 4 + c ^ 4",

		// Stair 31 Engine 4 false prime thresholds & subtraction traps
		"∀ p : Nat, NoetherPrime p → 5 ≤ p → (p ^ 4) % 240 = 1",
		"∀ p : Nat, NoetherPrime p → 3 ≤ p → (p ^ 2) % 24 = 1",
		"∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 4) % 480 = 1",
		"∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 6) % 504 = 1",
		"∀ p : Nat, NoetherPrime p → 5 ≤ p → 24 ∣ p ^ 2 - 26",

		// Stair 35 Int direct Z/MZ & multi-hyp CRT false claims
		"∀ (a : Int), (a * a) % 3 = 0 ∨ (a * a) % 3 = 2",
		"∀ (a : Int), (a * a) % 4 = 0 ∨ (a * a) % 4 = 2",
		"∀ (a : Int), (a * a * a) % 9 = 0 ∨ (a * a * a) % 9 = 1",
		"∀ (a : Int), a ≥ 2 → 5 ∣ (a ^ 4 - 1)",
		"∀ (a : Int), ¬ (5 ∣ a) → 25 ∣ (a ^ 4 - 1)",
		"∀ (a : Int), ¬ (4 ∣ a) → 4 ∣ (a ^ 2 - 1)",
		"∀ (x y : Int), 5 ∣ (x * x + y * y) → (5 ∣ x ∧ 5 ∣ y)",
		"∀ (a b : Int), a = b → a + 1 = b + 1",
	}
	for _, stmt := range falseStmts {
		if body, ok := SynthesizeQuotientProof(stmt); ok {
			t.Fatalf("synthesizer must NOT emit proof for false statement %q, got:\n%s", stmt, body)
		}
	}
}

func TestQuotientSynthesizerStair35IntDirectModZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{"s35_sqmod3_int", "∀ (a : Int), (a * a) % 3 = 0 ∨ (a * a) % 3 = 1"},
		{"s35_sqmod4_int", "∀ (a : Int), (a * a) % 4 = 0 ∨ (a * a) % 4 = 1"},
		{"s35_cubemod9_int", "∀ (a : Int), (a * a * a) % 9 = 0 ∨ (a * a * a) % 9 = 1 ∨ (a * a * a) % 9 = 8"},
		{"s35_cubemod9_left_paren", "∀ (a : Int), ((a * a * a) % 9 = 0 ∨ (a * a * a) % 9 = 1) ∨ (a * a * a) % 9 = 8"},
		{"s35_pow4mod16_int", "∀ (a : Int), (a ^ 4) % 16 = 0 ∨ (a ^ 4) % 16 = 1"},
		{"s35_odd_sq_mod8", "∀ (a : Int), a % 2 = 1 → (a * a) % 8 = 1"},
		{"s35_fermat_p5_ndvd_thresh", "∀ (a : Int), ¬ (5 ∣ a) → a ≥ 2 → 5 ∣ (a ^ 4 - 1)"},
		{"s35_fermat_p7_mod_neq_thresh", "∀ (a : Int), a % 7 ≠ 0 → a ≥ 3 → 7 ∣ (a ^ 6 - 1)"},
		{"s35_crt_multi_ndvd_35", "∀ (a : Int), ¬ (5 ∣ a) → ¬ (7 ∣ a) → a ≥ 10 → 35 ∣ (a ^ 12 - 1)"},
		{"s35_int_conj_div2_div3", "∀ (a : Int), 2 ∣ (a * a - a) ∧ 3 ∣ (a * a * a - a)"},
		{"s35_sum_sq_div3_both", "∀ (x y : Int), 3 ∣ (x * x + y * y) → (3 ∣ x ∧ 3 ∣ y)"},
		{"s35_pell_step_parity", "∀ (x y x1 : Int), x ≥ 1 → y ≥ 1 → x * x - 2 * y * y = 1 → x1 = 3 * x + 4 * y → x1 % 2 = 1"},
		{"s35_var_hygiene_k0", "∀ (_k0 : Int), (_k0 * _k0) % 3 = 0 ∨ (_k0 * _k0) % 3 = 1"},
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
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "number_theory",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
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

func TestQuotientCyclicPowerDescentZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{"s37_cyclic_cube_mod3", "∀ (x y z : Int), x ^ 3 + 3 * y ^ 3 + 9 * z ^ 3 = 0 → (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z)"},
		{"s37_unseen_cyclic_cube_mod5", "∀ (a b c : Int), a ^ 3 + 5 * b ^ 3 + 25 * c ^ 3 = 0 → (5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c)"},
		{"s37_unseen_cyclic_sq_mod2", "∀ (u v : Int), u ^ 2 + 2 * v ^ 2 = 0 → (2 ∣ u ∧ 2 ∣ v)"},
		{"s37_unseen_cyclic_joint_mod7", "∀ (p q r : Int), p ^ 2 + q ^ 2 + 7 * r ^ 2 = 0 → (7 ∣ p ∧ 7 ∣ q ∧ 7 ∣ r)"},
		{"s37_unseen_cyclic_cube_bonus_mod27", "∀ (x y z : Int), x ^ 3 + 3 * y ^ 3 + 9 * z ^ 3 = 0 → (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 27 ∣ (x ^ 3 + 3 * y ^ 3 + 9 * z ^ 3))"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeQuotientProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeQuotientProof to prove %q", tc.stmt)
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
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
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
		"∀ (x y z : Int), x ^ 3 + y ^ 3 + 3 * z ^ 3 = 0 → (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z)",
		"∀ (x y z : Int), x ^ 3 + 9 * y ^ 3 + 9 * z ^ 3 = 0 → (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z)",
		"∀ (x y z : Int), x ^ 3 + 3 * y ^ 3 + 9 * z ^ 3 = 1 → (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z)",
	}
	for _, stmt := range traps {
		if synth, ok := SynthesizeQuotientProof(stmt); ok {
			t.Errorf("must reject false claim %q, got:\n%s", stmt, synth)
		}
	}
}

func TestQuotientWave2Stair38(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "w2_crt_3mod_105",
			stmt: "∀ (r3 r5 r7 : Int),\n  (∃ x : Int, 0 ≤ x ∧ x < 105 ∧ (x - r3) % 3 = 0 ∧ (x - r5) % 5 = 0 ∧ (x - r7) % 7 = 0) ∧\n  (∀ x y : Int,\n    (x - r3) % 3 = 0 → (x - r5) % 5 = 0 → (x - r7) % 7 = 0 →\n    (y - r3) % 3 = 0 → (y - r5) % 5 = 0 → (y - r7) % 7 = 0 →\n    (x - y) % 105 = 0)",
		},
		{
			name: "w2_crt_4mod_210",
			stmt: "∀ (r2 r3 r5 r7 : Int),\n  (∃ x : Int, 0 ≤ x ∧ x < 210 ∧\n    (x - r2) % 2 = 0 ∧ (x - r3) % 3 = 0 ∧ (x - r5) % 5 = 0 ∧ (x - r7) % 7 = 0) ∧\n  (∀ x y : Int,\n    (x - y) % 2 = 0 → (x - y) % 3 = 0 → (x - y) % 5 = 0 → (x - y) % 7 = 0 →\n    (x - y) % 210 = 0)",
		},
		{
			name: "w2_crt_2mod_15",
			stmt: "∀ (r3 r5 : Int),\n  (∃ x : Int, 0 ≤ x ∧ x < 15 ∧ (x - r3) % 3 = 0 ∧ (x - r5) % 5 = 0) ∧\n  (∀ x y : Int, (x - y) % 3 = 0 → (x - y) % 5 = 0 → (x - y) % 15 = 0)",
		},
		{
			name: "w2_crt_parametric_bezout",
			stmt: normalizeBenchmarkStatement("∀ (m n u v a b : Int),\n  u * m + v * n = 1 →\n  let x := a * v * n + b * u * m\n  m ∣ (x - a) ∧ n ∣ (x - b) ∧\n  (∀ y : Int, m ∣ (y - a) → n ∣ (y - b) → (m * n) ∣ (y - x))"),
		},
		{
			name: "w2_qnr_mod23_sum_sq",
			stmt: "∀ (x y : Int),\n  23 ∣ (x * x + y * y) → (23 ∣ x ∧ 23 ∣ y ∧ 529 ∣ (x * x + y * y))",
		},
		{
			name: "w2_eisenstein_5z2",
			stmt: "∀ (x y z : Int),\n  x * x - x * y + y * y = 5 * (z * z) → x = 0 ∧ y = 0 ∧ z = 0",
		},
		{
			name: "w2_qnr_mod11_sum_sq",
			stmt: "∀ (x y : Int),\n  11 ∣ (x * x + y * y) → (11 ∣ x ∧ 11 ∣ y)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeQuotientProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeQuotientProof to prove %s:\n%s", tc.name, tc.stmt)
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
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored for %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms for %s: %s", tc.name, out.Axioms)
			}
		})
	}

	// False traps: non-coprime CRT and QR-discriminant quadratic forms must be rejected!
	rejects := []string{
		"∀ (r2 r4 : Int), (∃ x : Int, 0 ≤ x ∧ x < 8 ∧ (x - r2) % 2 = 0 ∧ (x - r4) % 4 = 0) ∧ (∀ x y : Int, (x - y) % 2 = 0 → (x - y) % 4 = 0 → (x - y) % 8 = 0)",
		"∀ (x y : Int), 13 ∣ (x * x + y * y) → (13 ∣ x ∧ 13 ∣ y)",
		"∀ (x y z : Int), x * x + y * y = 5 * (z * z) → x = 0 ∧ y = 0 ∧ z = 0",
	}
	for _, stmt := range rejects {
		if synth, ok := SynthesizeQuotientProof(stmt); ok {
			t.Errorf("must reject false claim %q, got:\n%s", stmt, synth)
		}
	}
}

func TestQuotientWave3WeightedSquares(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "w3_weighted_sq_1_2_5",
			stmt: "∀ (x y z : Int),\n  x * x + 2 * (y * y) = 5 * (z * z) → x = 0 ∧ y = 0 ∧ z = 0",
		},
		{
			name: "w3_weighted_sq_1_2_7",
			stmt: "∀ (x y z : Int),\n  x * x + 2 * (y * y) = 7 * (z * z) → x = 0 ∧ y = 0 ∧ z = 0",
		},
	}
	if _, ok := SynthesizeQuotientProof("∀ (x y z : Int), x * x + 3 * (y * y) = 7 * (z * z) → x = 0 ∧ y = 0 ∧ z = 0"); ok {
		t.Fatalf("must reject false weighted-squares statement (2, 1, 1 is a solution)")
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			norm := normalizeBenchmarkStatement(tc.stmt)
			synth, ok := SynthesizeQuotientProof(norm)
			if !ok {
				t.Fatalf("expected SynthesizeQuotientProof to prove %s:\n%s", tc.name, norm)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          norm,
				Domain:             "number_theory",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored for %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms for %s: %s", tc.name, out.Axioms)
			}
		})
	}
}

package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// orderDivSynthTestProposer wraps SynthesizeOrderDivProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type orderDivSynthTestProposer struct{}

func (orderDivSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeOrderDivProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeOrderDivProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestOrderDivSynthesizerProvesAllFourEnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// ====================================================================
		// Engine 1: Polynomial-Hypothesis Ideal / Pell Norm Invariance
		// ====================================================================
		{
			name:   "od_e1_pell_step_2",
			domain: "pell_diophantine",
			stmt:   "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1",
		},
		{
			name:   "od_e1_pell_doubling_general",
			domain: "pell_diophantine",
			stmt:   "∀ d x y : Int, x ^ 2 - d * y ^ 2 = 1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1",
		},
		{
			name:   "od_e1_pell_neg_unit_doubling",
			domain: "pell_diophantine",
			stmt:   "∀ d x y : Int, x ^ 2 - d * y ^ 2 = -1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1",
		},
		{
			name:   "od_e1_pell_mul_two_hyps",
			domain: "pell_diophantine",
			stmt:   "∀ d x y u v : Int, x ^ 2 - d * y ^ 2 = 1 → u ^ 2 - d * v ^ 2 = 1 → (x * u + d * y * v) ^ 2 - d * (x * v + y * u) ^ 2 = 1",
		},
		{
			name:   "od_e1_sum_zero_cubes",
			domain: "algebra",
			stmt:   "∀ a b c : Int, a + b + c = 0 → a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c",
		},
		{
			name:   "od_e1_buchberger_two_hyps_prod_zero",
			domain: "algebra",
			stmt:   "∀ a b c : Int, a + b = c → a ^ 2 + b ^ 2 = c ^ 2 → a * b = 0",
		},
		{
			name:   "od_e1_nat_poly_hyp_square",
			domain: "algebra",
			stmt:   "∀ x y : Nat, x ^ 2 = y ^ 2 + 1 → x ^ 4 = y ^ 4 + 2 * y ^ 2 + 1",
		},

		// ====================================================================
		// Engine 2: Geometric, Odd-Power & Mersenne Divisibility Induction
		// ====================================================================
		{
			name:   "od_e2_int_diff_pow",
			domain: "geometric_divisibility",
			stmt:   "∀ (a b : Int) (n : Nat), (a - b) ∣ (a ^ n - b ^ n)",
		},
		{
			name:   "od_e2_int_diff_pow_flipped_renamed",
			domain: "geometric_divisibility",
			stmt:   "∀ (k : Nat) (x y : Int), (y - x) ∣ (x ^ k - y ^ k)",
		},
		{
			name:   "od_e2_int_odd_sum_pow",
			domain: "geometric_divisibility",
			stmt:   "∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n + 1) + b ^ (2 * n + 1))",
		},
		{
			name:   "od_e2_nat_odd_sum_shifted",
			domain: "geometric_divisibility",
			stmt:   "∀ a b n : Nat, (a + b) ∣ (a ^ (2 * n + 3) + b ^ (2 * n + 3))",
		},
		{
			name:   "od_e2_int_even_diff_pow",
			domain: "geometric_divisibility",
			stmt:   "∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n) - b ^ (2 * n))",
		},
		{
			name:   "od_e2_nat_a_sub_1_ge1",
			domain: "geometric_divisibility",
			stmt:   "∀ a n : Nat, 1 ≤ a → (a - 1) ∣ (a ^ n - 1)",
		},
		{
			name:   "od_e2_nat_a_sub_1_pos",
			domain: "geometric_divisibility",
			stmt:   "∀ a n : Nat, 0 < a → (a - 1) ∣ (a ^ n - 1)",
		},
		{
			name:   "od_e2_mersenne_base2",
			domain: "geometric_divisibility",
			stmt:   "∀ a b : Nat, (2 ^ a - 1) ∣ (2 ^ (a * b) - 1)",
		},
		{
			name:   "od_e2_mersenne_var_base_commuted",
			domain: "geometric_divisibility",
			stmt:   "∀ c a b : Nat, (c ^ a - 1) ∣ (c ^ (b * a) - 1)",
		},
		{
			name:   "od_e2_mersenne_dvd_hyp_base3",
			domain: "geometric_divisibility",
			stmt:   "∀ a b : Nat, a ∣ b → (3 ^ a - 1) ∣ (3 ^ b - 1)",
		},

		// ====================================================================
		// Engine 3: Order-Theory, Discrete IVT, Pigeonhole, Average & Bipartite
		// ====================================================================
		{
			name:   "od_e3_monotone_injection",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat), (∀ a b : Nat, a < b → f a < f b) → ∀ n : Nat, n ≤ f n",
		},
		{
			name:   "od_e3_monotone_reordered_step_shift",
			domain: "order_pigeonhole",
			stmt:   "∀ (m : Nat) (g : Nat → Nat), (∀ x y, x < y → g x + 1 ≤ g y) → g 0 + m ≤ g m",
		},
		{
			name:   "od_e3_discrete_ivt_false_true",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = true → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
		},
		{
			name:   "od_e3_discrete_ivt_true_false_reordered",
			domain: "order_pigeonhole",
			stmt:   "∀ (m : Nat) (g : Nat → Bool), true = g 0 → false = g m → ∃ j : Nat, g j = true ∧ g (j + 1) = false ∧ j < m",
		},
		{
			name:   "od_e3_pigeonhole_sum_strict",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat) (n k : Nat), k * n < noetherSum f n → ∃ i : Nat, i < n ∧ k < f i",
		},
		{
			name:   "od_e3_pigeonhole_sum_nonstrict_comm",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat) (n k : Nat), 0 < n → n * k ≤ noetherSum f n → ∃ i : Nat, i < n ∧ k ≤ f i",
		},
		{
			name:   "od_e3_pigeonhole_sum_lower_dual",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat) (n k : Nat), noetherSum f n < k * n → ∃ i : Nat, i < n ∧ f i < k",
		},
		{
			name:   "od_e3_fin_dirichlet_pigeonhole",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat) (n : Nat), (∀ i : Nat, i < n + 1 → f i < n) → ∃ i j : Nat, i < j ∧ j < n + 1 ∧ f i = f j",
		},
		{
			name:   "od_e3_above_avg_sum",
			domain: "order_pigeonhole",
			stmt:   "∀ (f : Nat → Nat) (n : Nat), 0 < n → ∃ i : Nat, i < n ∧ noetherSum f n ≤ n * f i",
		},
		{
			name:   "od_e3_above_avg_degsum",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), 0 < n → ∃ u : Nat, u < n ∧ noetherDegSum adj n ≤ n * noetherDeg adj n u",
		},
		{
			name:   "od_e3_below_avg_sum_comm",
			domain: "order_pigeonhole",
			stmt:   "∀ (g : Nat → Nat) (m : Nat), 1 ≤ m → ∃ idx : Nat, g idx * m ≤ noetherSum g m ∧ idx < m",
		},
		{
			name:   "od_e3_bipartite_edge_cap",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (col : Nat → Bool) (n : Nat), (∀ u v, adj u v = adj v u) → (∀ u v, u < n → v < n → adj u v = true → col u ≠ col v) → 2 * noetherDegSum adj n ≤ n * n",
		},
		{
			name:   "od_e3_bipartite_div2_renamed",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (V : Nat) (G : Nat → Nat → Bool) (c : Nat → Bool), (∀ x y : Nat, x < V → y < V → G x y = true → c x ≠ c y) → noetherDegSum G V ≤ V * V / 2",
		},

		// ====================================================================
		// Engine 4: Generalized Squarefree-Composite & Ternary Quadratic Descent
		// ====================================================================
		{
			name:   "od_e4_sqrt6_irrational",
			domain: "deep_descent_primes",
			stmt:   "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a = 0 ∧ b = 0",
		},
		{
			name:   "od_e4_sqrt12_irrational",
			domain: "deep_descent_primes",
			stmt:   "∀ a b : Nat, a ^ 2 = 12 * b ^ 2 → a = 0 ∧ b = 0",
		},
		{
			name:   "od_e4_sqrt8_irrational_val3",
			domain: "deep_descent_primes",
			stmt:   "∀ a b : Nat, a ^ 2 = 8 * b ^ 2 → a = 0 ∧ b = 0",
		},
		{
			name:   "od_e4_sqrt24_irrational_expanded",
			domain: "deep_descent_primes",
			stmt:   "∀ x y : Nat, 24 * (y * y) = x * x → y = 0 ∧ x = 0",
		},
		{
			name:   "od_e4_cbrt12_irrational",
			domain: "deep_descent_primes",
			stmt:   "∀ a b : Nat, a ^ 3 = 12 * b ^ 3 → a = 0 ∧ b = 0",
		},
		{
			name:   "od_e4_cbrt4_irrational_int",
			domain: "deep_descent_primes",
			stmt:   "∀ a b : Int, a ^ 3 = 4 * b ^ 3 → a = 0 ∧ b = 0",
		},
		{
			name:   "od_e4_ternary_quad_3",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		},
		{
			name:   "od_e4_ternary_quad_7",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c : Nat, a ^ 2 + b ^ 2 = 7 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		},
		{
			name:   "od_e4_ternary_quad_15",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c : Nat, a ^ 2 + b ^ 2 = 15 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		},
		{
			name:   "od_e4_ternary_quad_27_int",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c : Int, a ^ 2 + b ^ 2 = 27 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		},
		{
			name:   "od_e4_ternary_quad_11_contrapositive",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c : Nat, 0 < c → a ^ 2 + b ^ 2 ≠ 11 * c ^ 2",
		},
		{
			name:   "od_e3_bipartite_hygiene_shadow",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (_u : Nat) (_v : Nat → Nat → Bool) (_m : Nat → Bool), (∀ a b, a < _u → b < _u → _v a b = true → _m a ≠ _m b) → 2 * noetherDegSum _v _u ≤ _u * _u",
		},
		{
			name:   "od_e4_4var_sum3sq_7",
			domain: "deep_descent_primes",
			stmt:   "∀ a b c d : Nat, a ^ 2 + b ^ 2 + c ^ 2 = 7 * d ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeOrderDivProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeOrderDivProof to synthesize proof for %q", tc.stmt)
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
			}, NewLemmaLibrary(), orderDivSynthTestProposer{}, leanBin, t.TempDir())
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

func TestOrderDivSynthesizerRejectsFalseAndLinearClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		// Engine 1 false implications & linear-only guard
		{"false_pell_step", "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (x + y) ^ 2 - 2 * y ^ 2 = 1"},
		{"false_pell_rhs_changed", "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 2"},
		{"false_sq_eq1_sign", "∀ x : Int, x ^ 2 = 1 → x = 1"},
		{"linear_only_guard_int", "∀ a b : Int, a = b → a + 1 = b + 1"},
		{"linear_only_guard_nat", "∀ a b : Nat, a + b = b + a"},

		// Engine 2 false divisibility claims
		{"false_even_sum_pow_int", "∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n) + b ^ (2 * n))"},
		{"false_a_sub_1_plus1", "∀ a n : Nat, 1 ≤ a → (a - 1) ∣ (a ^ n + 1)"},
		{"false_mersenne_plus1_exp", "∀ a b : Nat, (2 ^ a - 1) ∣ (2 ^ (a * b + 1) - 1)"},
		{"false_sum_dvd_any_pow", "∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ n + b ^ n)"},

		// Engine 3 false order / IVT / pigeonhole / average / bipartite claims
		{"false_monotone_nonstrict", "∀ (f : Nat → Nat), (∀ a b : Nat, a ≤ b → f a ≤ f b) → ∀ n : Nat, n ≤ f n"},
		{"false_monotone_strict_concl", "∀ (f : Nat → Nat), (∀ a b : Nat, a < b → f a < f b) → ∀ n : Nat, n < f n"},
		{"false_monotone_threshold_plus1", "∀ (f : Nat → Nat), (∀ a b : Nat, a < b → f a < f b) → ∀ n : Nat, 5 ≤ n → n + 1 ≤ f n"},
		{"false_ivt_same_endpoint", "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = false → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true"},
		{"false_ivt_tight_bound", "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = true → ∃ k : Nat, k + 1 < n ∧ f k = false ∧ f (k + 1) = true"},
		{"false_pigeonhole_nonstrict_no_pos", "∀ (f : Nat → Nat) (n k : Nat), k * n ≤ noetherSum f n → ∃ i : Nat, i < n ∧ k ≤ f i"},
		{"false_pigeonhole_fin_same_size", "∀ (f : Nat → Nat) (n : Nat), (∀ i : Nat, i < n → f i < n) → ∃ i j : Nat, i < j ∧ j < n ∧ f i = f j"},
		{"false_above_avg_no_pos", "∀ (f : Nat → Nat) (n : Nat), ∃ i : Nat, i < n ∧ noetherSum f n ≤ n * f i"},
		{"false_above_avg_strict", "∀ (f : Nat → Nat) (n : Nat), 0 < n → ∃ i : Nat, i < n ∧ noetherSum f n < n * f i"},
		{"false_bipartite_coeff3", "∀ (adj : Nat → Nat → Bool) (col : Nat → Bool) (n : Nat), (∀ u v, adj u v = adj v u) → (∀ u v, u < n → v < n → adj u v = true → col u ≠ col v) → 3 * noetherDegSum adj n ≤ n * n"},

		// Engine 4 false descent claims (perfect powers & representable ternary forms)
		{"false_sqrt4_perfect_sq", "∀ a b : Nat, a ^ 2 = 4 * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_sqrt9_perfect_sq", "∀ a b : Nat, a ^ 2 = 9 * b ^ 2 → a = 0 ∧ b = 0"},
		{"false_cbrt8_perfect_cube", "∀ a b : Nat, a ^ 3 = 8 * b ^ 3 → a = 0 ∧ b = 0"},
		{"false_cbrt27_perfect_cube", "∀ a b : Nat, a ^ 3 = 27 * b ^ 3 → a = 0 ∧ b = 0"},
		{"false_ternary_2", "∀ a b c : Nat, a ^ 2 + b ^ 2 = 2 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0"},
		{"false_ternary_5", "∀ a b c : Nat, a ^ 2 + b ^ 2 = 5 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0"},
		{"false_ternary_10", "∀ a b c : Nat, a ^ 2 + b ^ 2 = 10 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0"},
		{"false_ternary_9_even_exp", "∀ a b c : Nat, a ^ 2 + b ^ 2 = 9 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeOrderDivProof(tc.stmt); ok {
				t.Fatalf("SynthesizeOrderDivProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

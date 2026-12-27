package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// combGraphSynthTestProposer wraps SynthesizeCombGraphProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type combGraphSynthTestProposer struct{}

func (combGraphSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeCombGraphProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeCombGraphProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestCombGraphSynthesizerProvesFrontier30AndUnseenTheoremsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// Engine 1: Automated Inductive Telescoping `noetherSum` Synthesizer
		{
			name:   "f30_comb_fib_sq_sum",
			domain: "hard_combinatorics_graphs",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherFib k * noetherFib k) (n + 1) = noetherFib n * noetherFib (n + 1)",
		},
		{
			name:   "cg_e1_fib_odd_indices",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherFib (2 * k + 1)) n = noetherFib (2 * n)",
		},
		{
			name:   "cg_e1_fib_even_indices",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherFib (2 * k)) (n + 1) + 1 = noetherFib (2 * n + 1)",
		},
		{
			name:   "cg_e1_fib_sum_sub1",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherFib k) (n + 1) = noetherFib (n + 2) - 1",
		},
		{
			name:   "cg_e1_fib_sum_eta_bare",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum noetherFib (n + 1) + 1 = noetherFib (n + 2)",
		},
		{
			name:   "cg_e1_fact_sum_shifted",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => k * noetherFact k) (n + 1) + 1 = noetherFact (n + 1)",
		},
		{
			name:   "cg_e1_fact_sum_sub1",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => k * noetherFact k) (n + 1) = noetherFact (n + 1) - 1",
		},
		{
			name:   "cg_e1_sum_odds",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => 2 * k + 1) n = n * n",
		},
		{
			name:   "cg_e1_sum_cubes",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, 4 * noetherSum (fun k => k * k * k) (n + 1) = n * n * (n + 1) * (n + 1)",
		},
		{
			name:   "cg_e1_geom_base3",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, 2 * noetherSum (fun k => 3 ^ k) n + 1 = 3 ^ n",
		},
		{
			name:   "cg_e1_fib_step2_prod",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherFib k * noetherFib (k + 1)) (2 * n) = noetherFib (2 * n) * noetherFib (2 * n)",
		},
		{
			name:   "cg_e1_threshold_fib_sub1",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, 1 ≤ n → noetherSum (fun k => noetherFib k) n = noetherFib (n + 1) - 1",
		},
		{
			name:   "cg_e1_var_collision_hygiene",
			domain: "combinatorics",
			stmt:   "∀ _cg_k : Nat, noetherSum (fun _cg_ih => noetherFib _cg_ih * noetherFib _cg_ih) (_cg_k + 1) = noetherFib _cg_k * noetherFib (_cg_k + 1)",
		},
		{
			name:   "cg_e1_pow2_sub1",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => 2 ^ k) n = 2 ^ n - 1",
		},
		{
			name:   "cg_e1_sum_const_2var",
			domain: "combinatorics",
			stmt:   "∀ c n : Nat, noetherSum (fun _ => c) n = n * c",
		},

		// Engine 2: Fibonacci Addition-Law & Divisibility Synthesizer
		{
			name:   "f30_comb_fib_div",
			domain: "hard_combinatorics_graphs",
			stmt:   "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)",
		},
		{
			name:   "cg_e2_fib_div_commuted_renamed",
			domain: "recurrences",
			stmt:   "∀ y x : Nat, noetherFib x ∣ noetherFib (y * x)",
		},
		{
			name:   "cg_e2_fib_div_3m",
			domain: "recurrences",
			stmt:   "∀ m : Nat, noetherFib m ∣ noetherFib (3 * m)",
		},
		{
			name:   "cg_e2_fib_div_linear_comb",
			domain: "recurrences",
			stmt:   "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n + m)",
		},
		{
			name:   "cg_e2_fib_div_from_hyp",
			domain: "recurrences",
			stmt:   "∀ a b : Nat, a ∣ b → noetherFib a ∣ noetherFib b",
		},
		{
			name:   "cg_e2_fib_div_const_two",
			domain: "recurrences",
			stmt:   "∀ n : Nat, 2 ∣ noetherFib (3 * n)",
		},
		{
			name:   "cg_e2_fib_add_law",
			domain: "recurrences",
			stmt:   "∀ m k : Nat, noetherFib (m + k + 1) = noetherFib m * noetherFib k + noetherFib (m + 1) * noetherFib (k + 1)",
		},
		{
			name:   "cg_e2_fib_double_odd",
			domain: "recurrences",
			stmt:   "∀ n : Nat, noetherFib (2 * n + 1) = noetherFib n ^ 2 + noetherFib (n + 1) ^ 2",
		},
		{
			name:   "cg_e2_fib_double_even",
			domain: "recurrences",
			stmt:   "∀ n : Nat, noetherFib (2 * n + 2) = noetherFib (n + 1) * (noetherFib (n + 2) + noetherFib n)",
		},
		{
			name:   "cg_e2_fib_add_threshold",
			domain: "recurrences",
			stmt:   "∀ a b : Nat, 1 ≤ a → noetherFib (a + b) = noetherFib a * noetherFib (b + 1) + noetherFib (a - 1) * noetherFib b",
		},
		{
			name:   "cg_e2_fib_shift3",
			domain: "recurrences",
			stmt:   "∀ n : Nat, noetherFib (n + 3) = 2 * noetherFib (n + 1) + noetherFib n",
		},

		// Engine 3: Binomial / Pascal / Vandermonde Convolution Synthesizer
		{
			name:   "f30_comb_vandermonde",
			domain: "hard_combinatorics_graphs",
			stmt:   "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) = noetherChoose (m + n) r",
		},
		{
			name:   "cg_e3_vandermonde_commuted_reordered",
			domain: "combinatorics",
			stmt:   "∀ c b a : Nat, noetherChoose (b + a) c = noetherSum (fun j => noetherChoose b (c - j) * noetherChoose a j) (c + 1)",
		},
		{
			name:   "cg_e3_binom_sq_sum",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherChoose n k * noetherChoose n k) (n + 1) = noetherChoose (2 * n) n",
		},
		{
			name:   "cg_e3_binom_pow2_sq",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherChoose n k ^ 2) (n + 1) = noetherChoose (2 * n) n",
		},
		{
			name:   "cg_e3_binom_row_sum",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherChoose n k) (n + 1) = 2 ^ n",
		},
		{
			name:   "cg_e3_binom_row_sum_scaled_extended",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, 2 * noetherSum (fun k => noetherChoose n k) (n + 2) = 2 ^ (n + 1)",
		},
		{
			name:   "cg_e3_row_sum_inner_scale",
			domain: "combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => 3 * noetherChoose n k) (n + 1) = 3 * 2 ^ n",
		},
		{
			name:   "cg_e3_hockey_stick",
			domain: "combinatorics",
			stmt:   "∀ r n : Nat, noetherSum (fun k => noetherChoose (k + r) r) (n + 1) = noetherChoose (n + r + 1) (r + 1)",
		},
		{
			name:   "cg_e3_column_sum_zero",
			domain: "combinatorics",
			stmt:   "∀ r n : Nat, noetherSum (fun k => noetherChoose k r) (n + 1) = noetherChoose (n + 1) (r + 1)",
		},
		{
			name:   "cg_e3_diagonal_pascal_sum",
			domain: "combinatorics",
			stmt:   "∀ r n : Nat, noetherSum (fun k => noetherChoose (r + k) k) (n + 1) = noetherChoose (r + n + 1) n",
		},
		{
			name:   "cg_e3_choose_symmetry",
			domain: "combinatorics",
			stmt:   "∀ n k : Nat, k ≤ n → noetherChoose n (n - k) = noetherChoose n k",
		},
		{
			name:   "cg_e3_iterated_pascal",
			domain: "combinatorics",
			stmt:   "∀ n k : Nat, noetherChoose (n + 2) (k + 2) = noetherChoose n k + 2 * noetherChoose n (k + 1) + noetherChoose n (k + 2)",
		},

		// Engine 4: Extremal Triangle-Free / Simple Graph Synthesizer
		{
			name:   "f30_graph_mantel",
			domain: "hard_combinatorics_graphs",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 2 * noetherDegSum adj n ≤ n * n",
		},
		{
			name:   "cg_e4_mantel_div2_reordered_untyped",
			domain: "graph_theory",
			stmt:   "∀ (V : Nat) (G : Nat → Nat → Bool), (∀ a b c, a < V → b < V → c < V → G a b = true → G b c = true → G a c = false) → (∀ a b, G a b = G b a) → noetherDegSum G V ≤ V * V / 2",
		},
		{
			name:   "cg_e4_mantel_scaled_4_2",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 4 * noetherDegSum adj n ≤ 2 * n * n",
		},
		{
			name:   "cg_e4_mantel_flipped_ge_pow2_hygiene",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (_m : Nat), (∀ u v, adj u v = adj v u) → (∀ u v w, u < _m → v < _m → w < _m → adj u v = true → adj v w = true → adj u w = false) → _m ^ 2 ≥ 2 * noetherDegSum adj _m",
		},
		{
			name:   "cg_e4_mantel_direct_tf_no_sym",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v w, u < n → v < n → w < n → adj u v = true → adj u w = true → adj v w = false) → 2 * noetherDegSum adj n ≤ n * n",
		},
		{
			name:   "cg_e4_trifree_edge_deg_sum",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n u v : Nat), (∀ a b : Nat, adj a b = adj b a) → (∀ a b c : Nat, a < n → b < n → c < n → adj a b = true → adj b c = true → adj a c = false) → u < n → v < n → adj u v = true → noetherDeg adj n u + noetherDeg adj n v ≤ n",
		},
		{
			name:   "cg_e4_edge_deg_delayed_binders",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ a b, adj a b = adj b a) → (∀ a b c, a < n → b < n → c < n → adj a b = true → adj b c = true → adj a c = false) → ∀ u v : Nat, u < n → v < n → adj u v = true → noetherDeg adj n u + noetherDeg adj n v ≤ n",
		},
		{
			name:   "cg_e4_simple_deg_sum_plus_n",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u : Nat, adj u u = false) → noetherDegSum adj n + n ≤ n * n",
		},
		{
			name:   "cg_e4_simple_deg_sum_n_minus_1",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u : Nat, adj u u = false) → noetherDegSum adj n ≤ n * (n - 1)",
		},
		{
			name:   "cg_e4_simple_bounded_irrefl_sub",
			domain: "graph_theory",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u : Nat, u < n → adj u u = false) → noetherDegSum adj n ≤ n * n - n",
		},

		// Stair 33 Engine 4 Upgrade: General Turán's K_{r+1}-Free Extremal Graph Theorem (r ≥ 2)
		{
			name:   "a40_graph_turan_k4_free",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 3 * noetherDegSum adj n ≤ 2 * n * n",
		},
		{
			name:   "cg_e4_turan_k5_free",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (G : Nat → Nat → Bool) (V : Nat), (∀ u v : Nat, G u v = G v u) → (∀ u : Nat, G u u = false) → (∀ a b c d e : Nat, a < V → b < V → c < V → d < V → e < V → G a b = true → G c a = true → G a d = true → G a e = true → G b c = true → G d b = true → G b e = true → G c d = true → G c e = true → G e d = false) → 4 * noetherDegSum G V ≤ 3 * V * V",
		},
		{
			name:   "cg_e4_turan_k4_scaled_6_4_flipped_pow2",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 4 * n ^ 2 ≥ 6 * noetherDegSum adj n",
		},
		{
			name:   "cg_e4_turan_k4_div3",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → noetherDegSum adj n ≤ 2 * n * n / 3",
		},
		{
			name:   "cg_e4_turan_k4_neq_both_orientations",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → a ≠ b → b ≠ a → c ≠ d → d ≠ c → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 3 * noetherDegSum adj n ≤ 2 * n * n",
		},

		// Stair 33 Engine 5: Finite Ramsey R(3, 3) = 6 (R(3, 3) ≤ N for N ≥ 6)
		{
			name:   "a40_graph_ramsey_r33",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → ∃ u v w : Nat, u < 6 ∧ v < 6 ∧ w < 6 ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))",
		},
		{
			name:   "cg_e5_ramsey_r33_n7_rev_flipped",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (G : Nat → Nat → Bool), (∀ a b : Nat, G a b = G b a) → ∃ x y z : Nat, x < y ∧ y < z ∧ z < 7 ∧ ((G x y = false ∧ G y z = false ∧ G z x = false) ∨ (G x y = true ∧ G y z = true ∧ G z x = true))",
		},
		{
			name:   "cg_e5_ramsey_r33_parametric_n_ge_6",
			domain: "extremal_graph_ramsey",
			stmt:   "∀ (adj : Nat → Nat → Bool) (n : Nat), 6 ≤ n → (∀ u v : Nat, adj u v = adj v u) → ∃ u v w : Nat, u < n ∧ v < n ∧ w < n ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))",
		},

		// Stair 33 Engine 2 Upgrades: Full Fibonacci GCD & Signed Int Cassini / d'Ocagne
		{
			name:   "a40_comb_fib_gcd",
			domain: "deep_combinatorics",
			stmt:   "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) = noetherFib (Nat.gcd m n)",
		},
		{
			name:   "cg_e2_fib_gcd_commuted_flipped",
			domain: "deep_combinatorics",
			stmt:   "∀ y x : Nat, noetherFib (Nat.gcd x y) = Nat.gcd (noetherFib y) (noetherFib x)",
		},
		{
			name:   "cg_e2_fib_consec_coprime",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, Nat.gcd (noetherFib (n + 1)) (noetherFib n) = 1",
		},
		{
			name:   "a40_comb_cassini_int",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, (noetherFib (n + 2) : Int) * (noetherFib n : Int) - (noetherFib (n + 1) : Int) ^ 2 = (-1 : Int) ^ (n + 1)",
		},
		{
			name:   "cg_e2_cassini_int_shifted_n3",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, (noetherFib (n + 3) : Int) * (noetherFib n : Int) - (noetherFib (n + 2) : Int) * (noetherFib (n + 1) : Int) = (-1 : Int) ^ (n + 1)",
		},
		{
			name:   "cg_e2_cassini_int_sign_flip_n3",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, (noetherFib (n + 2) : Int) * (noetherFib (n + 1) : Int) - (noetherFib (n + 3) : Int) * (noetherFib n : Int) = (-1 : Int) ^ n",
		},
		{
			name:   "cg_e2_cassini_int_threshold_sub1",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, 1 ≤ n → (noetherFib (n + 1) : Int) * (noetherFib (n - 1) : Int) - (noetherFib n : Int) ^ 2 = (-1 : Int) ^ n",
		},
		{
			name:   "cg_e2_docagne_int_2var",
			domain: "deep_combinatorics",
			stmt:   "∀ m n : Nat, (noetherFib (m + n) : Int) * (noetherFib (n + 1) : Int) - (noetherFib (m + n + 1) : Int) * (noetherFib n : Int) = (-1 : Int) ^ n * (noetherFib m : Int)",
		},

		// Stair 33 Engine 3 Upgrades: Weighted Binomial Sum & Pascal Absorption
		{
			name:   "a40_comb_weighted_binom_sum",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) = n * 2 ^ n",
		},
		{
			name:   "cg_e3_weighted_binom_shifted",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => k * noetherChoose (n + 1) k) (n + 2) = (n + 1) * 2 ^ n",
		},
		{
			name:   "cg_e3_weighted_binom_scaled_commuted",
			domain: "deep_combinatorics",
			stmt:   "∀ n : Nat, noetherSum (fun k => noetherChoose n k * k) (n + 2) * 4 = 2 ^ (n + 1) * n",
		},
		{
			name:   "a40_comb_pascal_absorption",
			domain: "deep_combinatorics",
			stmt:   "∀ n k : Nat, (k + 1) * noetherChoose (n + 1) (k + 1) = (n + 1) * noetherChoose n k",
		},
		{
			name:   "cg_e3_pascal_absorption_threshold",
			domain: "deep_combinatorics",
			stmt:   "∀ n k : Nat, 1 ≤ k → 1 ≤ n → k * noetherChoose n k = n * noetherChoose (n - 1) (k - 1)",
		},
		{
			name:   "cg_e3_pascal_absorption_scaled_flipped",
			domain: "deep_combinatorics",
			stmt:   "∀ k n : Nat, 3 * (n + 1) * noetherChoose n k = 3 * noetherChoose (n + 1) (k + 1) * (k + 1)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeCombGraphProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeCombGraphProof to synthesize proof for %q", tc.stmt)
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
			}, NewLemmaLibrary(), combGraphSynthTestProposer{}, leanBin, t.TempDir())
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

func TestCombGraphSynthesizerRejectsFalseClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		{"false_fib_sum_off_by_one", "∀ n : Nat, noetherSum (fun k => noetherFib k) (n + 1) = noetherFib (n + 2)"},
		{"false_fib_sq_sum", "∀ n : Nat, noetherSum (fun k => noetherFib k * noetherFib k) (n + 1) = noetherFib (n + 1) * noetherFib (n + 1)"},
		{"false_fact_sum_missing_plus1", "∀ n : Nat, noetherSum (fun k => k * noetherFact k) n = noetherFact n"},
		{"false_fib_div_plus1", "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n + 1)"},
		{"false_fib_linear_add", "∀ m n : Nat, noetherFib (m + n) = noetherFib m + noetherFib n"},
		{"false_fib_add_swapped", "∀ m n : Nat, noetherFib (m + n + 1) = noetherFib m * noetherFib (n + 1) + noetherFib (m + 1) * noetherFib n"},
		{"false_vandermonde_rhs", "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) = noetherChoose (m + n) (r + 1)"},
		{"false_vandermonde_limit", "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) r = noetherChoose (m + n) r"},
		{"false_binom_row_sum_limit", "∀ n : Nat, noetherSum (fun k => noetherChoose n k) n = 2 ^ n"},
		{"false_central_binom_pow2", "∀ n : Nat, noetherChoose (2 * n) n = 2 ^ n"},
		{"false_choose_sym_no_hyp", "∀ n k : Nat, noetherChoose n (n - k) = noetherChoose n k"},
		{"false_mantel_3x_scaling", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 3 * noetherDegSum adj n ≤ n * n"},
		{"false_mantel_div3", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → noetherDegSum adj n ≤ n * n / 3"},
		{"false_mantel_no_trifree", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → 2 * noetherDegSum adj n ≤ n * n"},
		{"false_mantel_unsym_path_tf", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v w, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 2 * noetherDegSum adj n ≤ n * n"},
		{"false_simple_no_irrefl", "∀ (adj : Nat → Nat → Bool) (n : Nat), noetherDegSum adj n + n ≤ n * n"},
		{"false_edge_deg_no_edge", "∀ (adj : Nat → Nat → Bool) (n u v : Nat), (∀ a b : Nat, adj a b = adj b a) → (∀ a b c : Nat, a < n → b < n → c < n → adj a b = true → adj b c = true → adj a c = false) → u < n → v < n → noetherDeg adj n u + noetherDeg adj n v ≤ n"},
		{"false_edge_deg_strict", "∀ (adj : Nat → Nat → Bool) (n u v : Nat), (∀ a b : Nat, adj a b = adj b a) → (∀ a b c : Nat, a < n → b < n → c < n → adj a b = true → adj b c = true → adj a c = false) → u < n → v < n → adj u v = true → noetherDeg adj n u + noetherDeg adj n v < n"},
		// Stair 33 false-claim rejections
		{"false_ramsey_n5", "∀ (adj : Nat → Nat → Bool), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → ∃ u v w : Nat, u < 5 ∧ v < 5 ∧ w < 5 ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))"},
		{"false_ramsey_missing_color", "∀ (adj : Nat → Nat → Bool), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → ∃ u v w : Nat, u < 6 ∧ v < 6 ∧ w < 6 ∧ u < v ∧ v < w ∧ adj u v = true ∧ adj v w = true ∧ adj u w = true"},
		{"false_ramsey_rev_no_sym", "∀ (adj : Nat → Nat → Bool), ∃ u v w : Nat, u < 6 ∧ v < 6 ∧ w < 6 ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj w u = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj w u = false))"},
		{"false_turan_k4_mantel_bound", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 2 * noetherDegSum adj n ≤ n * n"},
		{"false_turan_k5_k4_bound", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d e : Nat, a < n → b < n → c < n → d < n → e < n → adj a b = true → adj a c = true → adj a d = true → adj a e = true → adj b c = true → adj b d = true → adj b e = true → adj c d = true → adj c e = true → adj d e = false) → 3 * noetherDegSum adj n ≤ 2 * n * n"},
		{"false_cassini_int_wrong_sign", "∀ n : Nat, (noetherFib (n + 2) : Int) * (noetherFib n : Int) - (noetherFib (n + 1) : Int) ^ 2 = (-1 : Int) ^ n"},
		{"false_shifted_cassini_wrong_sign", "∀ n : Nat, (noetherFib (n + 3) : Int) * (noetherFib n : Int) - (noetherFib (n + 2) : Int) * (noetherFib (n + 1) : Int) = (-1 : Int) ^ n"},
		{"false_weighted_binom_missing_2", "∀ n : Nat, noetherSum (fun k => k * noetherChoose n k) (n + 1) = n * 2 ^ n"},
		{"false_pascal_absorption_missing_hyp", "∀ n k : Nat, k * noetherChoose n k = n * noetherChoose (n - 1) (k - 1)"},
		{"false_fib_gcd_shift", "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) = noetherFib (Nat.gcd m (n + 1))"},
		{"false_ramsey_parametric_n_lt_100", "∀ (adj : Nat → Nat → Bool) (n : Nat), 6 ≤ n → (∀ u v : Nat, adj u v = adj v u) → ∃ u v w : Nat, u < n ∧ v < n ∧ w < n ∧ u < v ∧ v < w ∧ n < 100 ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))"},
		{"false_ramsey_parametric_n_ne_100", "∀ (adj : Nat → Nat → Bool) (n : Nat), 6 ≤ n → (∀ u v : Nat, adj u v = adj v u) → ∃ u v w : Nat, u < n ∧ v < n ∧ w < n ∧ u < v ∧ v < w ∧ n ≠ 100 ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))"},
		{"false_turan_concl_pair_in_prem", "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = true → adj c d = false) → 3 * noetherDegSum adj n ≤ 2 * n * n"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeCombGraphProof(tc.stmt); ok {
				t.Fatalf("SynthesizeCombGraphProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

func TestCombGraphWave2FinAndLetRecGraphsZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "cg_ramsey_r33_fin6",
			stmt: `∀ (red : Fin 6 → Fin 6 → Bool),
  ∃ (u v w : Fin 6), u.val < v.val ∧ v.val < w.val ∧
    ((red u v = true ∧ red v w = true ∧ red u w = true) ∨
     (red u v = false ∧ red v w = false ∧ red u w = false))`,
		},
		{
			name: "cg_bipartite_odd_cycles",
			stmt: `∀ (V : Type) (adj : V → V → Prop) (col : V → Bool),
  (∀ x y : V, adj x y → col x ≠ col y) →
  (∀ a b c : V, adj a b → adj b c → ¬ adj c a) ∧
  (∀ v0 v1 v2 v3 v4 : V,
    adj v0 v1 → adj v1 v2 → adj v2 v3 → adj v3 v4 → ¬ adj v4 v0)`,
		},
		{
			name: "cg_hall_3x3_iff",
			stmt: `∀ (G : Fin 3 → Fin 3 → Bool),
  ((∃ m0 m1 m2 : Fin 3, m0 ≠ m1 ∧ m1 ≠ m2 ∧ m0 ≠ m2 ∧
      G ⟨0, by decide⟩ m0 = true ∧ G ⟨1, by decide⟩ m1 = true ∧ G ⟨2, by decide⟩ m2 = true) ↔
   ((∀ i : Fin 3, ∃ j : Fin 3, G i j = true) ∧
    (∀ i1 i2 : Fin 3, i1 ≠ i2 → ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧
      (G i1 j1 = true ∨ G i2 j1 = true) ∧ (G i1 j2 = true ∨ G i2 j2 = true)) ∧
    (∀ j : Fin 3, ∃ i : Fin 3, G i j = true)))`,
		},
		{
			name: "cg_mixed_radix_fin_prod",
			stmt: `∀ (m n : Nat), m > 0 → n > 0 →
  (∀ (i : Fin m) (j : Fin n),
    i.val * n + j.val < m * n ∧
    (i.val * n + j.val) / n = i.val ∧
    (i.val * n + j.val) % n = j.val) ∧
  (∀ (k : Nat), k < m * n → k / n < m ∧ k % n < n ∧ (k / n) * n + k % n = k)`,
		},
		{
			name: "cg_konig_weak_duality",
			stmt: `let rec isDisjointM : List (Nat × Nat) → Prop
  | [] => True
  | e :: es =>
    (∀ f : Nat × Nat, f ∈ es → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    isDisjointM es
∀ (M : List (Nat × Nat)) (C : List Nat),
  isDisjointM M →
  (∀ e : Nat × Nat, e ∈ M → e.1 ∈ C ∨ e.2 ∈ C) →
  M.length ≤ C.length`,
		},
		{
			name: "cg_bipartite_fubini",
			stmt: `let rec rDeg : (Nat → Nat → Bool) → Nat → Nat → Nat
  | _, _, 0 => 0
  | G, i, n + 1 => rDeg G i n + (if G i n then 1 else 0)
let rec cDeg : (Nat → Nat → Bool) → Nat → Nat → Nat
  | _, 0, _ => 0
  | G, m + 1, j => cDeg G m j + (if G m j then 1 else 0)
let rec sRows : (Nat → Nat → Bool) → Nat → Nat → Nat
  | _, 0, _ => 0
  | G, m + 1, n => sRows G m n + rDeg G m n
let rec sCols : (Nat → Nat → Bool) → Nat → Nat → Nat
  | _, _, 0 => 0
  | G, m, n + 1 => sCols G m n + cDeg G m n
∀ (G : Nat → Nat → Bool) (m n dL dR : Nat),
  sRows G m n = sCols G m n ∧
  ((∀ i : Nat, i < m → rDeg G i n ≥ dL) →
   (∀ j : Nat, j < n → cDeg G m j ≤ dR) →
   m * dL ≤ n * dR)`,
		},
		{
			name: "cg_euler_planar_deg5",
			stmt: `let rec sumD : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | deg, k + 1 => sumD deg k + deg k
∀ (deg : Nat → Nat) (V E : Nat),
  V ≥ 3 → E ≤ 3 * V - 6 → sumD deg V = 2 * E →
  ∃ i : Nat, i < V ∧ deg i ≤ 5`,
		},
		{
			name: "cg_landau_king",
			stmt: `let rec oDeg : Nat → (Nat → Nat → Bool) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, beat, u => oDeg k beat u + (if beat u k then 1 else 0)
∀ (n : Nat) (beat : Nat → Nat → Bool) (u v : Nat),
  u < n → v < n →
  (∀ x : Nat, x < n → beat x x = false) →
  (∀ x y : Nat, x < n → y < n → x ≠ y → (beat x y = true ∨ beat y x = true)) →
  (∀ w : Nat, w < n → oDeg n beat w ≤ oDeg n beat u) →
  v = u ∨ beat u v = true ∨ ∃ w : Nat, w < n ∧ beat u w = true ∧ beat w v = true`,
		},
		{
			name: "cg_deg_sum_diam2",
			stmt: `let rec dg : Nat → (Nat → Nat → Bool) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, adj, u => dg k adj u + (if adj u k then 1 else 0)
∀ (n : Nat) (adj : Nat → Nat → Bool) (u v : Nat),
  u < n → v < n → u ≠ v →
  (∀ x : Nat, x < n → adj x x = false) →
  (∀ x y : Nat, x < n → y < n → adj x y = adj y x) →
  dg n adj u + dg n adj v ≥ n - 1 →
  adj u v = true ∨ ∃ w : Nat, w < n ∧ adj u w = true ∧ adj w v = true`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			norm := normalizeBenchmarkStatement(tc.stmt)
			tac, ok := SynthesizeCombGraphProof(norm)
			if !ok {
				t.Fatalf("SynthesizeCombGraphProof declined %s", tc.name)
			}
			if err := VerifyCandidateProofBody(tac); err != nil {
				t.Fatalf("anti-cheat rejected %s: %v\n%s", tc.name, err, tac)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          norm,
				Domain:             "combinatorics_graphs",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop error on %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
				t.Fatalf("expected PROVED for %s, got %+v\nTactic:\n%s", tc.name, out, tac)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms on %s: %s", tc.name, out.Axioms)
			}
		})
	}

	// False Ramsey K5 MUST be rejected.
	k5 := `∀ (red : Fin 5 → Fin 5 → Bool), (∀ x y : Fin 5, red x y = red y x) → ∃ (u v w : Fin 5), u.val < v.val ∧ v.val < w.val ∧ ((red u v = true ∧ red v w = true ∧ red u w = true) ∨ (red u v = false ∧ red v w = false ∧ red u w = false))`
	if tac, ok := SynthesizeCombGraphProof(normalizeBenchmarkStatement(k5)); ok {
		t.Fatalf("must reject false K5 Ramsey, got:\n%s", tac)
	}
}

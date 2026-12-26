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
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeCombGraphProof(tc.stmt); ok {
				t.Fatalf("SynthesizeCombGraphProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

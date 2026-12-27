package vade

import (
	"context"
	"strings"
	"testing"
)

func TestSymbolicEngineNamesOrderAndImmutability(t *testing.T) {
	got := SymbolicEngineNames()
	want := []string{
		"quotient_ring",
		"gcd_descent",
		"algebraic_gap_cone_sos",
		"threshold_induction",
		"comb_graph",
		"order_div_descent",
		"prime_nt_field",
		"rat_field",
		"algebra_list",
		"ho_quantifier",
		"adt_struct",
		"analysis_complex",
		"multi_step_composer",
	}
	if len(got) != len(want) {
		t.Fatalf("SymbolicEngineNames() len=%d, want %d (%v)", len(got), len(want), got)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("SymbolicEngineNames()[%d]=%q, want %q", i, got[i], want[i])
		}
	}
	got[0] = "mutated_first"
	got[len(got)-1] = "mutated_last"
	fresh := SymbolicEngineNames()
	if fresh[0] != "quotient_ring" || fresh[len(fresh)-1] != "multi_step_composer" {
		t.Fatalf("SymbolicEngineNames() returned mutable shared slice: %v", fresh)
	}
}

func TestSymbolicEngineDispatchesAndProvesAllEightEnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name       string
		stmt       string
		wantEngine string
		domain     string
	}{
		{
			name:       "sym_quot_fermat_7",
			stmt:       "∀ n : Nat, (n ^ 7) % 7 = n % 7",
			wantEngine: "quotient_ring",
			domain:     "number_theory",
		},
		{
			name:       "sym_quot_pyth_60",
			stmt:       "∀ a b c : Int, a * a + b * b = c * c → (60 : Int) ∣ a * b * c",
			wantEngine: "quotient_ring",
			domain:     "number_theory",
		},
		{
			name:       "sym_quot_prime_pow4_mod240",
			stmt:       "∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 4) % 240 = 1",
			wantEngine: "quotient_ring",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_imo1959_p1",
			stmt:       "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_sq_dvd_quad",
			stmt:       "∀ a b : Nat, Nat.gcd a b * Nat.gcd a b ∣ (a * a + 3 * a * b + b * b)",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_prime_cbrt_irrational",
			stmt:       "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_alg_cyclic_cubic",
			stmt:       "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_alg_4var_am_gm",
			stmt:       "∀ a b c d : Nat, 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_alg_int_sos_cs",
			stmt:       "∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_ind_cube_lt_pow2",
			stmt:       "∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_ind_pow3_lt_fact",
			stmt:       "∀ n : Nat, 7 ≤ n → 3 ^ n < noetherFact n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_ind_bernoulli_quad",
			stmt:       "∀ n x : Nat, 2 + 2 * n * x + n * (n - 1) * x * x ≤ 2 * (1 + x) ^ n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_comb_fib_div",
			stmt:       "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_comb_vandermonde",
			stmt:       "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) = noetherChoose (m + n) r",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_comb_graph_mantel",
			stmt:       "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 2 * noetherDegSum adj n ≤ n * n",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_od_pell_doubling",
			stmt:       "∀ d x y : Int, x ^ 2 - d * y ^ 2 = 1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1",
			wantEngine: "order_div_descent",
			domain:     "pell_diophantine",
		},
		{
			name:       "sym_od_int_diff_pow",
			stmt:       "∀ (a b : Int) (n : Nat), (a - b) ∣ (a ^ n - b ^ n)",
			wantEngine: "order_div_descent",
			domain:     "geometric_divisibility",
		},
		{
			name:       "sym_od_discrete_ivt",
			stmt:       "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = true → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
			wantEngine: "order_div_descent",
			domain:     "order_pigeonhole",
		},
		{
			name:       "sym_od_ternary_quad_3",
			stmt:       "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
			wantEngine: "order_div_descent",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_bezout_int",
			stmt:       "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_fermat_little_gen",
			stmt:       "∀ p a : Nat, NoetherPrime p → (a ^ p) % p = a % p",
			wantEngine: "prime_nt_field",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_wilson_gen",
			stmt:       "∀ p : Nat, NoetherPrime p → (noetherFact (p - 1) + 1) % p = 0",
			wantEngine: "prime_nt_field",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_sum_two_sq_prime3mod4",
			stmt:       "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_inf_primes_mod4_eq3",
			stmt:       "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_prime_sq_diff_dvd24",
			stmt:       "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_rf_nesbitt",
			stmt:       "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → (3 : Rat) / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
			wantEngine: "rat_field",
			domain:     "rat_inequalities",
		},
		{
			name:       "sym_rf_titu3",
			stmt:       "∀ (a b c x y z : Rat), 0 < x → 0 < y → 0 < z → (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z",
			wantEngine: "rat_field",
			domain:     "rat_inequalities",
		},
		{
			name:       "sym_rf_partial_frac",
			stmt:       "∀ (a b : Rat), a - b ≠ 0 → a + b ≠ 0 → 1 / (a - b) - 1 / (a + b) = 2 * b / (a ^ 2 - b ^ 2)",
			wantEngine: "rat_field",
			domain:     "rat_field_identities",
		},
		{
			name:       "sym_al_group_shoe_sock",
			stmt:       "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b, inv (op a b) = op (inv b) (inv a)",
			wantEngine: "algebra_list",
			domain:     "abstract_algebra_matrices",
		},
		{
			name:       "sym_al_eckmann_hilton",
			stmt:       "∀ (M : Type) (op1 op2 : M → M → M) (e : M), (∀ x, op1 e x = x) → (∀ x, op1 x e = x) → (∀ x, op2 e x = x) → (∀ x, op2 x e = x) → (∀ a b c d, op1 (op2 a b) (op2 c d) = op2 (op1 a c) (op1 b d)) → ∀ a b, op1 a b = op1 b a",
			wantEngine: "algebra_list",
			domain:     "abstract_algebra_matrices",
		},
		{
			name:       "sym_al_list_rev_append",
			stmt:       "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse ys ++ List.reverse xs",
			wantEngine: "algebra_list",
			domain:     "structural_lists",
		},
		{
			name:       "sym_al_list_filter_len",
			stmt:       "∀ (α : Type) (p : α → Bool) (xs : List α), List.length (List.filter p xs) ≤ List.length xs",
			wantEngine: "algebra_list",
			domain:     "structural_lists",
		},
		{
			name:       "sym_al_mat2_assoc",
			stmt:       "∀ (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Int), (a1 * b1 + a2 * b3) * c1 + (a1 * b2 + a2 * b4) * c3 = a1 * (b1 * c1 + b2 * c3) + a2 * (b3 * c1 + b4 * c3) ∧ (a3 * b1 + a4 * b3) * c2 + (a3 * b2 + a4 * b4) * c4 = a3 * (b1 * c2 + b2 * c4) + a4 * (b3 * c2 + b4 * c4)",
			wantEngine: "algebra_list",
			domain:     "abstract_algebra_matrices",
		},
		{
			name:       "sym_hoq_galois",
			stmt:       "∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ x ≤ R y) → ((∀ (a b : Nat), a ≤ b → L a ≤ L b) ∧ (∀ (x : Nat), x ≤ R (L x)))",
			wantEngine: "ho_quantifier",
			domain:     "quantifier_higher_order",
		},
		{
			name:       "sym_hoq_cantor",
			stmt:       "∀ (α : Type) (φ : α → (α → Prop)), ¬ (∀ (P : α → Prop), ∃ (a : α), ∀ (x : α), φ a x ↔ P x)",
			wantEngine: "ho_quantifier",
			domain:     "quantifier_higher_order",
		},
		{
			name:       "sym_an_harmonic_limit",
			stmt:       "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) - 0 ∧ 1 / ((n : Rat) + 1) - 0 < ε",
			wantEngine: "analysis_complex",
			domain:     "epsilon_limits_cauchy",
		},
		{
			name:       "sym_an_deriv_quadratic",
			stmt:       "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - 2 * x ∧ ((x + h) ^ 2 - x ^ 2) / h - 2 * x < ε",
			wantEngine: "analysis_complex",
			domain:     "derivatives_convexity_rat",
		},
		{
			name:       "sym_an_complex_reciprocal",
			stmt:       "∀ (a b : Rat), a ≠ 0 ∨ b ≠ 0 → a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1 ∧ a * (-b / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0",
			wantEngine: "analysis_complex",
			domain:     "complex_gaussian_field",
		},
		{
			name:       "sym_an_bitvec_adder_demorgan",
			stmt:       "∀ (w : Nat) (x y : BitVec w), x + y = (x ^^^ y) + ((x &&& y) <<< 1)",
			wantEngine: "analysis_complex",
			domain:     "bitvec_hardware_algebra",
		},
		{
			name:       "sym_comp_conj_prime240_exp_cube",
			stmt:       "∀ p n : Nat, NoetherPrime p → 7 ≤ p → 10 ≤ n → (p ^ 4) % 240 = 1 ∧ n ^ 3 < 2 ^ n",
			wantEngine: "multi_step_composer",
			domain:     "cross_domain_conj",
		},
		{
			name:       "sym_comp_desc_sqrt6_cube_sum",
			stmt:       "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a ^ 3 + b ^ 3 = 0",
			wantEngine: "multi_step_composer",
			domain:     "descent_consequence",
		},
		{
			name:       "sym_comp_bridge_fib_gcd_sum",
			stmt:       "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) ∣ noetherFib (m + n)",
			wantEngine: "multi_step_composer",
			domain:     "fib_gcd_div_bridge",
		},
		{
			name:       "sym_comp_trans_amgm3_sq_pow2",
			stmt:       "∀ a b c n : Nat, 5 ≤ n → 3 * a * b * c + n * n < a ^ 3 + b ^ 3 + c ^ 3 + 2 ^ n",
			wantEngine: "multi_step_composer",
			domain:     "ineq_transitivity_chain",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			hit, ok := SynthesizeSymbolicProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeSymbolicProof declined %q", tc.stmt)
			}
			if hit.Engine != tc.wantEngine {
				t.Fatalf("SynthesizeSymbolicProof(%q) engine=%q, want %q", tc.stmt, hit.Engine, tc.wantEngine)
			}
			if err := VerifyCandidateProofBody(hit.Tactic); err != nil {
				t.Fatalf("anti-cheat guard rejected synthesized tactic: %v\n%s", err, hit.Tactic)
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
				t.Fatalf("expected PROVED on attempt 1 via OfflineTacticProposer, got %+v", out)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
			if strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("proof used native_decide/ofReduceBool: %s", out.Axioms)
			}
		})
	}
}

func TestSymbolicEngineAtomicVsComposedRouting(t *testing.T) {
	// Stage-1 atomic theorems must be claimed by SynthesizeAtomicSymbolicProof
	// and retain their exact atomic engine label through SynthesizeSymbolicProof.
	atomicCases := []struct {
		stmt       string
		wantEngine string
	}{
		{"∀ n : Nat, (n ^ 7) % 7 = n % 7", SymbolicEngineQuotientRing},
		{"∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1", SymbolicEngineGCDDescent},
		{"∀ a b c d : Nat, 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4", SymbolicEngineAlgebraicGapCone},
		{"∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n", SymbolicEngineThresholdInduction},
		{"∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)", SymbolicEngineCombGraph},
		{"∀ d x y : Int, x ^ 2 - d * y ^ 2 = 1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1", SymbolicEngineOrderDivDescent},
		{"∀ p a : Nat, NoetherPrime p → (a ^ p) % p = a % p", SymbolicEnginePrimeNTField},
		{"∀ (a b : Rat), 0 < a → 0 < b → 2 ≤ a / b + b / a", SymbolicEngineRatField},
		{"∀ (α : Type) (xs : List α), List.reverse (List.reverse xs) = xs", SymbolicEngineAlgebraList},
		{"∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ x ≤ R y) → (∀ (x : Nat), x ≤ R (L x))", SymbolicEngineHOQuantifier},
		{"∀ (α β γ : Type) (m : Option α) (f : α → Option β) (g : β → Option γ), Option.bind (Option.bind m f) g = Option.bind m (fun x => Option.bind (f x) g)", SymbolicEngineADTStruct},
		{"∀ (w : Nat) (x y : BitVec w), ~~~(x &&& y) = ~~~x ||| ~~~y", SymbolicEngineAnalysis},
	}
	for _, tc := range atomicCases {
		atomHit, atomOK := SynthesizeAtomicSymbolicProof(tc.stmt)
		if !atomOK || atomHit.Engine != tc.wantEngine {
			t.Fatalf("SynthesizeAtomicSymbolicProof(%q) = (%q, %v), want (%q, true)", tc.stmt, atomHit.Engine, atomOK, tc.wantEngine)
		}
		fullHit, fullOK := SynthesizeSymbolicProof(tc.stmt)
		if !fullOK || fullHit.Engine != tc.wantEngine {
			t.Fatalf("SynthesizeSymbolicProof(%q) = (%q, %v), want atomic Stage-1 (%q, true)", tc.stmt, fullHit.Engine, fullOK, tc.wantEngine)
		}
	}

	// Stage-2 composed theorems must be declined by SynthesizeAtomicSymbolicProof
	// and solved by SynthesizeSymbolicProof under SymbolicEngineMultiStepComposer.
	composedCases := []string{
		"∀ p n : Nat, NoetherPrime p → 7 ≤ p → 10 ≤ n → (p ^ 4) % 240 = 1 ∧ n ^ 3 < 2 ^ n",
		"∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a ^ 3 + b ^ 3 = 0",
		"∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ a ^ 2 + 5 * a * b + 7 * b ^ 2",
		"∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) + noetherSum (fun k => noetherChoose n k) (n + 1) = (n + 1) * 2 ^ n",
		"∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) ∣ noetherFib (m + n)",
		"∀ a b c n : Nat, 5 ≤ n → 3 * a * b * c + n * n < a ^ 3 + b ^ 3 + c ^ 3 + 2 ^ n",
	}
	for _, stmt := range composedCases {
		if atomHit, atomOK := SynthesizeAtomicSymbolicProof(stmt); atomOK {
			t.Fatalf("SynthesizeAtomicSymbolicProof must decline multi-step theorem %q, got engine=%q", stmt, atomHit.Engine)
		}
		fullHit, fullOK := SynthesizeSymbolicProof(stmt)
		if !fullOK || fullHit.Engine != SymbolicEngineMultiStepComposer {
			t.Fatalf("SynthesizeSymbolicProof(%q) = (%q, %v), want (%q, true)", stmt, fullHit.Engine, fullOK, SymbolicEngineMultiStepComposer)
		}
		if err := VerifyCandidateProofBody(fullHit.Tactic); err != nil {
			t.Fatalf("anti-cheat guard rejected composed tactic for %q: %v", stmt, err)
		}
	}
}

func TestSymbolicEngineRejectsFalseAndLinearClaims(t *testing.T) {
	rejects := []string{
		"∀ a b : Nat, a + b = b + a",
		"∀ a b : Nat, a + b + 0 = b + a",
		"∀ a b : Int, a = b → a + 1 = b + 1",
		"∀ n : Nat, 4 ≤ n → n * n < 2 ^ n",
		"∀ n : Nat, 9 ≤ n → n ^ 3 < 2 ^ n",
		"∀ n : Nat, 3 ≤ n → 2 ^ n < noetherFact n",
		"∀ a b : Nat, a * a + b * b ≤ 2 * a * b",
		"∀ n : Nat, (n ^ 4) % 4 = n % 4",
		"∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a * b * b + b * c * c + c * a * a",
		"∀ n : Nat, Nat.gcd (2 * n) (4 * n) = 1",
		"∀ a b : Nat, Nat.gcd a b ^ 2 ∣ a * a + a",
		"∀ p a b : Nat, NoetherPrime p → a ^ 3 = p ^ 3 * b ^ 3 → a = 0 ∧ b = 0",
		"∀ m n : Nat, noetherFib m ∣ noetherFib (m * n + 1)",
		"∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 3 * noetherDegSum adj n ≤ n * n",
		"∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (x + y) ^ 2 - 2 * y ^ 2 = 1",
		"∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n) + b ^ (2 * n))",
		"∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = false → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
		"∀ a b c : Nat, a ^ 2 + b ^ 2 = 5 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		"∀ a b : Nat, ∃ x y : Nat, Nat.gcd a b = x * a + y * b",
		"∀ p a : Nat, NoetherPrime p → (a ^ (p - 1)) % p = a % p",
		"∀ p a b : Nat, NoetherPrime p → p % 4 = 1 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
		"∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 2",
		"∀ n : Nat, ∃ n : Nat, n < n ∧ NoetherPrime n ∧ n % 4 = 3",
		"∀ p q : Nat, NoetherPrime p → NoetherPrime q → 3 ≤ p → 3 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
		"∀ (f : Bool → Bool) (b : Bool), f (f b) = b",
		"∀ (f : Nat → Nat) (B : Nat), B ≥ 1 → (∀ (x : Nat), x ≤ B → f x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		"∀ (g : Nat → Int) (N : Nat), g 0 < 0 → 0 < g (N + 1) → ∃ (k : Nat), k ≤ N + 1 ∧ g k = 0",
		"∀ (R : Nat → Nat → Prop), (∀ (x : Nat), ∃ (y : Nat), R x y) → ∃ (s : Nat), ∀ (x : Nat), R x (x + s) ∨ R x s",
	}
	for _, c := range Compose30Benchmark() {
		if c.ExpectRefuted {
			rejects = append(rejects, c.Conjecture.Statement)
		}
	}
	for _, c := range Universal40Benchmark() {
		if c.ExpectRefuted {
			rejects = append(rejects, c.Conjecture.Statement)
		}
	}
	for _, c := range Analysis40Benchmark() {
		if c.ExpectRefuted {
			rejects = append(rejects, c.Conjecture.Statement)
		}
	}
	for _, stmt := range rejects {
		if hit, ok := SynthesizeAtomicSymbolicProof(stmt); ok {
			t.Fatalf("SynthesizeAtomicSymbolicProof must NOT claim %q, got engine=%q:\n%s", stmt, hit.Engine, hit.Tactic)
		}
		if hit, ok := SynthesizeSymbolicProof(stmt); ok {
			t.Fatalf("SynthesizeSymbolicProof must NOT claim %q, got engine=%q:\n%s", stmt, hit.Engine, hit.Tactic)
		}
	}
}

func TestSymbolicEngineTier15TelemetryInEscalatingProposer(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	neverCalled := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("AI proposer should not be invoked for Tier 1.5 symbolic hit %q", conj.Name)
		return "", nil
	}}
	ep := NewEscalatingProposer(NewStrategyMemory(), neverCalled, neverCalled, 2)

	conjs := []LeanConjecture{
		{Name: "t15_quot", Statement: "∀ n : Nat, (n ^ 5) % 5 = n % 5", Domain: "number_theory", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_gcd", Statement: "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1", Domain: "hard_primes_gcd", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_alg", Statement: "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3", Domain: "inequalities", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_ind", Statement: "∀ n : Nat, 5 ≤ n → n * n < 2 ^ n", Domain: "induction", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_comb", Statement: "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)", Domain: "hard_combinatorics_graphs", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_od", Statement: "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1", Domain: "pell_diophantine", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_prime_nt", Statement: "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)", Domain: "deep_number_theory", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_rat_field", Statement: "∀ (a b : Rat), 0 < a → 0 < b → 2 ≤ a / b + b / a", Domain: "rat_inequalities", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_algebra_list", Statement: "∀ (α : Type) (xs : List α), List.reverse (List.reverse xs) = xs", Domain: "structural_lists", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_ho_quantifier", Statement: "∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ x ≤ R y) → (∀ (x : Nat), x ≤ R (L x))", Domain: "quantifier_higher_order", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_adt_struct", Statement: "∀ (α β γ : Type) (m : Option α) (f : α → Option β) (g : β → Option γ), Option.bind (Option.bind m f) g = Option.bind m (fun x => Option.bind (f x) g)", Domain: "adt_algorithms", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_analysis_complex", Statement: "∀ (w : Nat) (x y : BitVec w), ~~~(x &&& y) = ~~~x ||| ~~~y", Domain: "bitvec_hardware_algebra", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_composer", Statement: "∀ p n : Nat, NoetherPrime p → 7 ≤ p → 10 ≤ n → (p ^ 4) % 240 = 1 ∧ n ^ 3 < 2 ^ n", Domain: "cross_domain_conj", MaxAttempts: 1, SkipCounterexample: true},
	}
	for _, c := range conjs {
		out, err := ProveConjectureLoop(ctx, c, NewLemmaLibrary(), ep, leanBin, t.TempDir())
		if err != nil || out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
			t.Fatalf("Tier 1.5 failed for %q: out=%+v err=%v", c.Name, out, err)
		}
	}

	st := ep.Stats()
	if st.OfflineHits != 13 || st.PrimaryCalls != 0 || st.EscalatedCalls != 0 {
		t.Fatalf("expected OfflineHits=13 Primary=0 Escalated=0, got %+v", st)
	}
	for _, eng := range SymbolicEngineNames() {
		if st.SymbolicEngineHits[eng] != 1 {
			t.Fatalf("expected SymbolicEngineHits[%q]=1, got %+v", eng, st.SymbolicEngineHits)
		}
	}
}

func TestBenchmarkResolveSuiteIncludesFrontier30Apex40Compose30AndUniversal40(t *testing.T) {
	f30, err := ResolveBenchmarkSuite("frontier30")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(frontier30) failed: %v", err)
	}
	if len(f30) != 30 {
		t.Fatalf("expected 30 cases in frontier30, got %d", len(f30))
	}
	a40, err := ResolveBenchmarkSuite("apex40")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(apex40) failed: %v", err)
	}
	if len(a40) != 40 {
		t.Fatalf("expected 40 cases in apex40, got %d", len(a40))
	}
	c30, err := ResolveBenchmarkSuite("compose30")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(compose30) failed: %v", err)
	}
	if len(c30) != 30 {
		t.Fatalf("expected 30 cases in compose30, got %d", len(c30))
	}
	u40, err := ResolveBenchmarkSuite("universal40")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(universal40) failed: %v", err)
	}
	if len(u40) != 40 {
		t.Fatalf("expected 40 cases in universal40, got %d", len(u40))
	}
	an40, err := ResolveBenchmarkSuite("analysis40")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(analysis40) failed: %v", err)
	}
	if len(an40) != 40 {
		t.Fatalf("expected 40 cases in analysis40, got %d", len(an40))
	}
	m50, err := ResolveBenchmarkSuite("master50")
	if err != nil || len(m50) != 50 {
		t.Fatalf("ResolveBenchmarkSuite(master50) got len=%d err=%v", len(m50), err)
	}
	oly, err := ResolveBenchmarkSuite("olympiad30")
	if err != nil || len(oly) != 30 {
		t.Fatalf("ResolveBenchmarkSuite(olympiad30) got len=%d err=%v", len(oly), err)
	}
	all, err := ResolveBenchmarkSuite("all")
	if err != nil || len(all) < 230 {
		t.Fatalf("ResolveBenchmarkSuite(all) got len=%d err=%v", len(all), err)
	}
	allNames := make(map[string]bool, len(all))
	for _, c := range all {
		if allNames[c.Conjecture.Name] {
			t.Fatalf("duplicate benchmark case %q in ResolveBenchmarkSuite(all)", c.Conjecture.Name)
		}
		allNames[c.Conjecture.Name] = true
	}
	for _, c := range c30 {
		if !allNames[c.Conjecture.Name] {
			t.Fatalf("ResolveBenchmarkSuite(all) missing compose30 case %q", c.Conjecture.Name)
		}
	}
	for _, c := range u40 {
		if !allNames[c.Conjecture.Name] {
			t.Fatalf("ResolveBenchmarkSuite(all) missing universal40 case %q", c.Conjecture.Name)
		}
	}
	for _, c := range an40 {
		if !allNames[c.Conjecture.Name] {
			t.Fatalf("ResolveBenchmarkSuite(all) missing analysis40 case %q", c.Conjecture.Name)
		}
	}
	if _, err := ResolveBenchmarkSuite("bogus_suite"); err == nil {
		t.Fatalf("expected error for unknown suite")
	} else if !strings.Contains(err.Error(), "analysis40") || !strings.Contains(err.Error(), "universal40") || !strings.Contains(err.Error(), "compose30") {
		t.Fatalf("expected unknown suite error to list analysis40, universal40, and compose30, got %v", err)
	}
}

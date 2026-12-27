package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// recurrenceSynthTestProposer wraps SynthesizeRecurrenceProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type recurrenceSynthTestProposer struct{}

func (recurrenceSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeRecurrenceProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeRecurrenceProof declined %q", conj.Statement)
	}
	if err := VerifyCandidateProofBody(body); err != nil {
		return "", fmt.Errorf("VerifyCandidateProofBody rejected synthesized proof: %w\n%s", err, body)
	}
	return body, nil
}

func TestRecurrenceSynthesizerLiveLean4AllEnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// ====================================================================
		// Engine R1 — 1st-Order Telescoping Accumulator Induction
		// ====================================================================
		{
			name:   "r1_nicomachus_cubes_folded",
			domain: "combinatorics",
			stmt:   "let rec sumCubes : Nat → Nat | 0 => 0 | n + 1 => sumCubes n + (n + 1) ^ 3; ∀ (n : Nat), 4 * sumCubes n = (n * (n + 1)) ^ 2",
		},
		{
			name:   "r1_nicomachus_cubes_multiline",
			domain: "combinatorics",
			stmt:   "let rec sumCubes : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumCubes n + (n + 1) ^ 3\n∀ (n : Nat), 4 * sumCubes n = (n * (n + 1)) ^ 2",
		},
		{
			name:   "r1_hockey_stick_choose2_folded",
			domain: "combinatorics",
			stmt:   "let rec sumPairs : Nat → Nat | 0 => 0 | n + 1 => sumPairs n + (n + 1) * n / 2; ∀ (n : Nat), 6 * sumPairs n = (n + 1) * n * (n - 1)",
		},
		{
			name:   "r1_alternating_sum_squares_int",
			domain: "combinatorics",
			stmt:   "let rec altSq : Nat → Int | 0 => 0 | n + 1 => (Int.ofNat (n + 1)) ^ 2 - altSq n; ∀ (n : Nat), 2 * altSq n = Int.ofNat (n * (n + 1))",
		},
		{
			name:   "r1_plutarch_triangular_sq",
			domain: "discovery_seed",
			stmt:   "let rec tri : Nat → Nat | 0 => 0 | n + 1 => tri n + (n + 1); ∀ (n : Nat), 8 * tri n + 1 = (2 * n + 1) * (2 * n + 1)",
		},
		{
			name:   "r1_dual_sum_fib_squares_folded",
			domain: "discovery_seed",
			stmt:   "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; let rec sumFibSq : Nat → Nat | 0 => 0 | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1); ∀ (n : Nat), sumFibSq n = fib n * fib (n + 1)",
		},
		{
			name:   "r1_dual_sum_fib_squares_multiline",
			domain: "discovery_seed",
			stmt:   "let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\nlet rec sumFibSq : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1)\n∀ (n : Nat), sumFibSq n = fib n * fib (n + 1)",
		},
		{
			name:   "r1_unseen_sum_squares_exact_div",
			domain: "combinatorics",
			stmt:   "let rec sqSum : Nat → Nat | 0 => 0 | m + 1 => sqSum m + (m + 1) * (m + 1); ∀ (m : Nat), 6 * sqSum m = m * (m + 1) * (2 * m + 1)",
		},
		{
			name:   "r1_unseen_alpha_renamed_hygiene",
			domain: "combinatorics",
			stmt:   "let rec _rc_main : Nat → Nat | 0 => 0 | _rc_k + 1 => _rc_main _rc_k + (2 * _rc_k + 1); ∀ (_rc_ih : Nat), _rc_main _rc_ih = _rc_ih * _rc_ih",
		},
		{
			name:   "r1_unseen_geom_sum_pow2",
			domain: "combinatorics",
			stmt:   "let rec gp : Nat → Nat | 0 => 0 | k + 1 => gp k + 2 ^ k; ∀ (n : Nat), gp n + 1 = 2 ^ n",
		},

		// ====================================================================
		// Engine R2 — Order-2 / Order-3 Linear Recurrence Tuple Induction
		// ====================================================================
		{
			name:   "r2_fib_consecutive_coprime",
			domain: "recurrences",
			stmt:   "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), Nat.gcd (fib (n + 1)) (fib n) = 1",
		},
		{
			name:   "r2_unseen_pell_consecutive_coprime_swapped",
			domain: "recurrences",
			stmt:   "let rec p : Nat → Nat | 0 => 0 | 1 => 1 | k + 2 => 2 * p (k + 1) + p k; ∀ (m : Nat), Nat.gcd (p m) (p (m + 1)) = 1",
		},
		{
			name:   "r2_unseen_const_gcd3",
			domain: "recurrences",
			stmt:   "let rec g : Nat → Nat | 0 => 3 | 1 => 6 | k + 2 => 3 * g (k + 1) + g k; ∀ (n : Nat), Nat.gcd (g (n + 1)) (g n) = 3",
		},
		{
			name:   "r2_char_roots_2n_plus_3n",
			domain: "recurrences",
			stmt:   "let rec u : Nat → Nat | 0 => 2 | 1 => 5 | n + 2 => 5 * u (n + 1) - 6 * u n; ∀ (n : Nat), u n = 2 ^ n + 3 ^ n",
		},
		{
			name:   "r2_unseen_char_roots_pow2_plus_1",
			domain: "recurrences",
			stmt:   "let rec w : Nat → Nat | 0 => 2 | 1 => 3 | k + 2 => 3 * w (k + 1) - 2 * w k; ∀ (m : Nat), w m = 2 ^ m + 1",
		},
		{
			name:   "r2_lucas_never_div5_and_pos_folded",
			domain: "cross_domain_compose",
			stmt:   "let rec lucas : Nat → Nat | 0 => 2 | 1 => 1 | n + 2 => lucas (n + 1) + lucas n; ∀ (n : Nat), lucas n % 5 ≠ 0 ∧ lucas n ≥ 1",
		},
		{
			name:   "r2_lucas_never_div5_and_pos_multiline",
			domain: "cross_domain_compose",
			stmt:   "let rec lucas : Nat → Nat\n  | 0 => 2\n  | 1 => 1\n  | n + 2 => lucas (n + 1) + lucas n\n∀ (n : Nat), lucas n % 5 ≠ 0 ∧ lucas n ≥ 1",
		},
		{
			name:   "r2_geom_sum_rec_even_index_div4",
			domain: "cross_domain_compose",
			stmt:   "let rec u : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => 4 * u (n + 1) - 3 * u n; ∀ (n : Nat), u (n + 1) = 3 * u n + 1 ∧ u (2 * n) % 4 = 0",
		},
		{
			name:   "r2_unseen_standalone_sub_rec_even_mod4",
			domain: "cross_domain_compose",
			stmt:   "let rec v : Nat → Nat | 0 => 0 | 1 => 1 | k + 2 => 4 * v (k + 1) - 3 * v k; ∀ (m : Nat), v (2 * m) % 4 = 0",
		},
		{
			name:   "r2_unseen_fib_3n_div2",
			domain: "recurrences",
			stmt:   "let rec f : Nat → Nat | 0 => 0 | 1 => 1 | k + 2 => f (k + 1) + f k; ∀ (n : Nat), 2 ∣ f (3 * n)",
		},
		{
			name:   "r2_jacobsthal_parity_closed",
			domain: "discovery_seed",
			stmt:   "let rec jac : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => jac (n + 1) + 2 * jac n; ∀ (k : Nat), 3 * jac (2 * k) + 1 = 2 ^ (2 * k) ∧ 3 * jac (2 * k + 1) = 2 ^ (2 * k + 1) + 1",
		},
		{
			name:   "r2_tribonacci_pow2_bound",
			domain: "discovery_seed",
			stmt:   "let rec trib : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 1 | n + 3 => trib (n + 2) + trib (n + 1) + trib n; ∀ (n : Nat), trib n < 2 ^ n",
		},
		{
			name:   "r2_unseen_fib_pow2_bound",
			domain: "recurrences",
			stmt:   "let rec q : Nat → Nat | 0 => 0 | 1 => 1 | k + 2 => q (k + 1) + q k; ∀ (n : Nat), q n ≤ 2 ^ n",
		},

		// ====================================================================
		// Engine R3 — 2x2 Companion-Matrix Quadratic Invariants & Addition/Doubling Laws
		// ====================================================================
		{
			name:   "r3_axiomatic_fib_cassini_sq_one",
			domain: "recurrences",
			stmt:   "∀ (F : Nat → Int), F 0 = 0 → F 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → ∀ (n : Nat), (F (n + 1) * F (n + 1) - F (n + 2) * F n) ^ 2 = 1",
		},
		{
			name:   "r3_unseen_axiomatic_signed_cassini",
			domain: "recurrences",
			stmt:   "∀ (G : Nat → Int), (∀ j : Nat, G (j + 2) = G (j + 1) + G j) → G 1 = 1 → G 0 = 0 → ∀ (m : Nat), G (m + 1) * G (m + 1) - G (m + 2) * G m = (-1 : Int) ^ m",
		},
		{
			name:   "r3_axiomatic_lucas_fib_invariant_16",
			domain: "recurrences",
			stmt:   "∀ (F L : Nat → Int), F 0 = 0 → F 1 = 1 → L 0 = 2 → L 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → (∀ k : Nat, L (k + 2) = L (k + 1) + L k) → ∀ (n : Nat), (L n * L n - 5 * F n * F n) ^ 2 = 16",
		},
		{
			name:   "r3_dual_pell_companion_norm_folded",
			domain: "discovery_seed",
			stmt:   "let rec pell : Nat → Int | 0 => 0 | 1 => 1 | n + 2 => 2 * pell (n + 1) + pell n; let rec comp : Nat → Int | 0 => 1 | 1 => 1 | n + 2 => 2 * comp (n + 1) + comp n; ∀ (n : Nat), (comp n * comp n - 2 * pell n * pell n) ^ 2 = 1",
		},
		{
			name:   "r3_dual_pell_companion_norm_multiline",
			domain: "discovery_seed",
			stmt:   "let rec pell : Nat → Int\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => 2 * pell (n + 1) + pell n\nlet rec comp : Nat → Int\n  | 0 => 1\n  | 1 => 1\n  | n + 2 => 2 * comp (n + 1) + comp n\n∀ (n : Nat), (comp n * comp n - 2 * pell n * pell n) ^ 2 = 1",
		},
		{
			name:   "r3_putnam_1999_a3_pell_sum_of_squares",
			domain: "recurrences",
			stmt:   "let rec a : Nat → Nat | 0 => 1 | 1 => 2 | n + 2 => 2 * a (n + 1) + a n; ∀ (n : Nat), a n * a n + a (n + 1) * a (n + 1) = a (2 * n + 2)",
		},
		{
			name:   "r3_fib_duplication_diff",
			domain: "discovery_seed",
			stmt:   "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), fib (n + 2) * fib (n + 2) - fib n * fib n = fib (2 * n + 2)",
		},
		{
			name:   "r3_unseen_fib_double_odd_sq",
			domain: "recurrences",
			stmt:   "let rec f : Nat → Nat | 0 => 0 | 1 => 1 | k + 2 => f (k + 1) + f k; ∀ (n : Nat), f (2 * n + 1) = f n * f n + f (n + 1) * f (n + 1)",
		},
		{
			name:   "r3_unseen_pell_cassini_sq_one",
			domain: "recurrences",
			stmt:   "∀ (P : Nat → Int), P 0 = 0 → P 1 = 1 → (∀ k : Nat, P (k + 2) = 2 * P (k + 1) + P k) → ∀ (n : Nat), (P (n + 1) * P (n + 1) - P (n + 2) * P n) ^ 2 = 1",
		},
		{
			name:   "r3_unseen_binary_fib_addition_law",
			domain: "recurrences",
			stmt:   "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (m k : Nat), fib (m + k + 1) = fib m * fib k + fib (m + 1) * fib (k + 1)",
		},
		{
			name:   "r1_unseen_threshold_tri",
			domain: "combinatorics",
			stmt:   "let rec tri : Nat → Nat | 0 => 0 | n + 1 => tri n + (n + 1); ∀ (n : Nat), n ≥ 1 → 2 * tri n = n * (n + 1)",
		},
		{
			name:   "r2_unseen_odd_mod_invariant",
			domain: "recurrences",
			stmt:   "let rec b : Nat → Nat | 0 => 1 | 1 => 3 | n + 2 => b (n + 1) + 2 * b n; ∀ (n : Nat), b n % 2 = 1",
		},
		{
			name:   "r3_unseen_fib_double_even_zero_split",
			domain: "recurrences",
			stmt:   "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), fib (2 * n) + fib n * fib n = 2 * fib n * fib (n + 1)",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Verify dispatch through SynthesizeCombGraphProof and SynthesizeSymbolicProof.
			hit, ok := SynthesizeSymbolicProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeSymbolicProof declined %s:\n%s", tc.name, tc.stmt)
			}
			if hit.Engine != SymbolicEngineCombGraph {
				t.Fatalf("expected engine %q, got %q", SymbolicEngineCombGraph, hit.Engine)
			}
			if err := VerifyCandidateProofBody(hit.Tactic); err != nil {
				t.Fatalf("VerifyCandidateProofBody rejected tactic for %s: %v\n%s", tc.name, err, hit.Tactic)
			}

			outDir := t.TempDir()
			conj := LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}
			outcome, err := ProveConjectureLoop(ctx, conj, nil, recurrenceSynthTestProposer{}, leanBin, outDir)
			if err != nil {
				t.Fatalf("ProveConjectureLoop(%s) returned error: %v", tc.name, err)
			}
			if !outcome.VerifiedByLean || outcome.EpistemicStatus != "PROVED" {
				t.Fatalf("ProveConjectureLoop(%s) failed: status=%s attempts=%d err=%s\ntactic:\n%s",
					tc.name, outcome.EpistemicStatus, outcome.Attempts, outcome.LastError, hit.Tactic)
			}
			if strings.Contains(outcome.Axioms, "sorryAx") ||
				strings.Contains(outcome.Axioms, "ofReduceBool") ||
				strings.Contains(outcome.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axiom in %s: %s", tc.name, outcome.Axioms)
			}
		})
	}
}

func TestRecurrenceSynthesizerRejectsFalseClaims(t *testing.T) {
	falseCases := []struct {
		name string
		stmt string
	}{
		{
			name: "trap_fib_shifted_pow2_base_fail_folded",
			stmt: "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), fib (n + 2) < 2 ^ n",
		},
		{
			name: "trap_fib_shifted_pow2_base_fail_multiline",
			stmt: "let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\n∀ (n : Nat), fib (n + 2) < 2 ^ n",
		},
		{
			name: "false_cassini_unsigned_wrong_sign",
			stmt: "∀ (F : Nat → Int), F 0 = 0 → F 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → ∀ (n : Nat), F (n + 1) * F (n + 1) - F (n + 2) * F n = 1",
		},
		{
			name: "false_cassini_wrong_const_4",
			stmt: "∀ (F : Nat → Int), F 0 = 0 → F 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → ∀ (n : Nat), (F (n + 1) * F (n + 1) - F (n + 2) * F n) ^ 2 = 4",
		},
		{
			name: "false_lucas_mod3_cycle",
			stmt: "let rec lucas : Nat → Nat | 0 => 2 | 1 => 1 | n + 2 => lucas (n + 1) + lucas n; ∀ (n : Nat), lucas n % 3 ≠ 0 ∧ lucas n ≥ 1",
		},
		{
			name: "false_char_roots_off_by_one",
			stmt: "let rec u : Nat → Nat | 0 => 2 | 1 => 5 | n + 2 => 5 * u (n + 1) - 6 * u n; ∀ (n : Nat), u n = 2 ^ n + 3 ^ n + 1",
		},
		{
			name: "false_tribonacci_tight_shifted_bound",
			stmt: "let rec trib : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 1 | n + 3 => trib (n + 2) + trib (n + 1) + trib n; ∀ (n : Nat), trib (n + 1) < 2 ^ n",
		},
		{
			name: "false_nicomachus_wrong_coeff",
			stmt: "let rec sumCubes : Nat → Nat | 0 => 0 | n + 1 => sumCubes n + (n + 1) ^ 3; ∀ (n : Nat), 4 * sumCubes n = (n * (n + 1)) ^ 2 + 1",
		},
		{
			name: "false_pell_sum_sq_wrong_index",
			stmt: "let rec a : Nat → Nat | 0 => 1 | 1 => 2 | n + 2 => 2 * a (n + 1) + a n; ∀ (n : Nat), a n * a n + a (n + 1) * a (n + 1) = a (2 * n + 1)",
		},
		{
			name: "false_fib_consecutive_gcd_2",
			stmt: "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), Nat.gcd (fib (n + 1)) (fib n) = 2",
		},
		{
			name: "false_jacobsthal_parity_missing_one",
			stmt: "let rec jac : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => jac (n + 1) + 2 * jac n; ∀ (k : Nat), 3 * jac (2 * k) = 2 ^ (2 * k) ∧ 3 * jac (2 * k + 1) = 2 ^ (2 * k + 1) + 1",
		},
		{
			name: "false_lucas_fib_invariant_wrong_const",
			stmt: "∀ (F L : Nat → Int), F 0 = 0 → F 1 = 1 → L 0 = 2 → L 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → (∀ k : Nat, L (k + 2) = L (k + 1) + L k) → ∀ (n : Nat), (L n * L n - 5 * F n * F n) ^ 2 = 4",
		},
	}

	for _, tc := range falseCases {
		t.Run(tc.name, func(t *testing.T) {
			if tac, ok := SynthesizeRecurrenceProof(tc.stmt); ok {
				t.Fatalf("SynthesizeRecurrenceProof MUST reject false claim %s, got tactic:\n%s", tc.name, tac)
			}
			if tac, ok := SynthesizeCombGraphProof(tc.stmt); ok {
				t.Fatalf("SynthesizeCombGraphProof MUST reject false claim %s, got tactic:\n%s", tc.name, tac)
			}
		})
	}
}

func TestRecurrenceStair37GeneralZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "s37_chebyshev_parametric_pell",
			stmt: "let rec chebT : Int → Nat → Int\n  | _, 0 => 1\n  | x, 1 => x\n  | x, n + 2 => 2 * x * chebT x (n + 1) - chebT x n\nlet rec chebU : Int → Nat → Int\n  | _, 0 => 0\n  | _, 1 => 1\n  | x, n + 2 => 2 * x * chebU x (n + 1) - chebU x n\n∀ (x : Int) (n : Nat), (chebT x n) ^ 2 - (x ^ 2 - 1) * (chebU x n) ^ 2 = 1",
		},
		{
			name: "s37_perrin_order3_mod2_period7",
			stmt: "let rec perrin : Nat → Nat\n  | 0 => 3\n  | 1 => 0\n  | 2 => 2\n  | n + 3 => perrin (n + 1) + perrin n\n∀ (n : Nat), perrin (n + 7) % 2 = perrin n % 2",
		},
		{
			name: "s37_unseen_padovan_mod2_period7",
			stmt: "let rec pad : Nat → Nat | 0 => 1 | 1 => 1 | 2 => 1 | n + 3 => pad (n + 1) + pad n; ∀ (n : Nat), pad (n + 7) % 2 = pad n % 2",
		},
		{
			name: "s37_nonlinear_sylvester_coprime",
			stmt: "let rec sylv : Nat → Nat\n  | 0 => 2\n  | n + 1 => sylv n * sylv n - sylv n + 1\n∀ (n : Nat), Nat.gcd (sylv (n + 1)) (sylv n) = 1 ∧ sylv n ≥ 2",
		},
		{
			name: "s37_unseen_nonlinear_prod_plus1",
			stmt: "let rec qseq : Nat → Nat | 0 => 3 | n + 1 => qseq n * (qseq n + 1) + 1; ∀ (n : Nat), Nat.gcd (qseq (n + 1)) (qseq n) = 1 ∧ qseq n ≥ 3",
		},
		{
			name: "s37_coupled3_orthogonal_sphere",
			stmt: "∀ (orbX orbY orbZ : Nat → Int), (∀ k : Nat, orbX (k + 1) = 2 * orbX k + 2 * orbY k - orbZ k) → (∀ k : Nat, orbY (k + 1) = 2 * orbX k - orbY k + 2 * orbZ k) → (∀ k : Nat, orbZ (k + 1) = 2 * orbY k + 2 * orbZ k - orbX k) → ∀ (n : Nat), (orbX n) ^ 2 + (orbY n) ^ 2 + (orbZ n) ^ 2 = (9 : Int) ^ n * ((orbX 0) ^ 2 + (orbY 0) ^ 2 + (orbZ 0) ^ 2)",
		},
		{
			name: "s37_unseen_coupled2_rotation_scaling",
			stmt: "∀ (u v : Nat → Int), (∀ k : Nat, u (k + 1) = u k - 2 * v k) → (∀ k : Nat, v (k + 1) = 2 * u k + v k) → ∀ (n : Nat), (u n) ^ 2 + (v n) ^ 2 = (5 : Int) ^ n * ((u 0) ^ 2 + (v 0) ^ 2)",
		},
		{
			name: "s37_stern_brocot_coprime_walk",
			stmt: "∀ (sbP sbQ : Nat → Nat), sbP 0 = 1 → sbQ 0 = 1 → (∀ k : Nat, sbP (k + 1) = sbP k + 2 * sbQ k) → (∀ k : Nat, sbQ (k + 1) = sbP k + sbQ k) → ∀ (n : Nat), Nat.gcd (sbP n) (sbQ n) = 1",
		},
		{
			name: "s37_unseen_unimodular_general_base",
			stmt: "∀ (p q : Nat → Nat), (∀ k : Nat, p (k + 1) = 2 * p k + q k) → (∀ k : Nat, q (k + 1) = p k + q k) → ∀ (n : Nat), Nat.gcd (p n) (q n) = Nat.gcd (p 0) (q 0)",
		},
		{
			name: "s37_factorial_weighted_telescoping",
			stmt: "let rec fact : Nat → Nat\n  | 0 => 1\n  | n + 1 => (n + 1) * fact n\nlet rec wsum : Nat → Nat\n  | 0 => 0\n  | n + 1 => wsum n + (n + 1) * fact (n + 1)\n∀ (n : Nat), wsum n + 1 = fact (n + 1)",
		},
		{
			name: "s37_pell2_odd_and_exp_growth",
			stmt: "let rec px : Nat → Nat\n  | 0 => 1\n  | 1 => 3\n  | n + 2 => 6 * px (n + 1) - px n\n∀ (n : Nat), px n % 2 = 1 ∧ px n ≥ 3 ^ n",
		},
		{
			name: "s37_unseen_pell3_exp_growth",
			stmt: "let rec qx : Nat → Nat | 0 => 1 | 1 => 2 | n + 2 => 4 * qx (n + 1) - qx n; ∀ (n : Nat), qx n ≥ 2 ^ n",
		},
		{
			name: "s37_recurrence_mod4_two_sq_gap",
			stmt: "let rec wseq : Nat → Int\n  | 0 => 3\n  | 1 => 7\n  | n + 2 => 4 * wseq (n + 1) + wseq n\n∀ (n : Nat) (x y : Int), (wseq n - x * x - y * y) ^ 2 ≥ 1",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeRecurrenceProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeRecurrenceProof to prove %q", tc.name)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "recurrences_combinatorics",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms: %s", out.Axioms)
			}
		})
	}

	traps := []string{
		"let rec perrin : Nat → Nat | 0 => 3 | 1 => 0 | 2 => 2 | n + 3 => perrin (n + 1) + perrin n; ∀ (n : Nat), perrin (n + 5) % 2 = perrin n % 2",
		"let rec px : Nat → Nat | 0 => 1 | 1 => 3 | n + 2 => 6 * px (n + 1) - px n; ∀ (n : Nat), px n ≥ 6 ^ n",
		"∀ (p q : Nat → Nat), p 0 = 1 → q 0 = 1 → (∀ k : Nat, p (k + 1) = 2 * p k + 2 * q k) → (∀ k : Nat, q (k + 1) = p k + 3 * q k) → ∀ (n : Nat), Nat.gcd (p n) (q n) = 1",
		"let rec wseq : Nat → Int | 0 => 1 | 1 => 5 | n + 2 => 4 * wseq (n + 1) + wseq n; ∀ (n : Nat) (x y : Int), (wseq n - x * x - y * y) ^ 2 ≥ 1",
	}
	for _, stmt := range traps {
		if synth, ok := SynthesizeRecurrenceProof(stmt); ok {
			t.Errorf("must reject false claim %q, got:\n%s", stmt, synth)
		}
	}
}

func TestRecurrenceWave2CombinatorialLetRecZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "rc_cantor_pairing",
			stmt: `let rec tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)
∀ (x1 y1 x2 y2 : Nat),
  tri (x1 + y1) + y1 = tri (x2 + y2) + y2 → x1 = x2 ∧ y1 = y2`,
		},
		{
			name: "rc_pascal_vandermonde",
			stmt: `let rec bnm : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | a + 1, b + 1 => bnm a b + bnm a (b + 1)
let rec vConv : Nat → Nat → Nat → Nat → Nat
  | m, n, r, 0 => bnm m 0 * bnm n r
  | m, n, r, j + 1 => vConv m n r j + bnm m (j + 1) * bnm n (r - (j + 1))
∀ (m n r : Nat), vConv m n r r = bnm (m + n) r`,
		},
		{
			name: "rc_derangement_equiv",
			stmt: `let rec dEul : Nat → Int
  | 0 => 1
  | 1 => 0
  | n + 2 => (Int.ofNat (n + 1)) * (dEul (n + 1) + dEul n)
let rec dAlt : Nat → Int
  | 0 => 1
  | n + 1 => (Int.ofNat (n + 1)) * dAlt n + (if (n + 1) % 2 == 0 then 1 else -1)
∀ (n : Nat), dEul n = dAlt n`,
		},
		{
			name: "rc_fib_self_conv",
			stmt: `let rec fibI : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fibI (n + 1) + fibI n
let rec fcAux : Nat → Nat → Int
  | n, 0 => fibI 0 * fibI n
  | n, k + 1 => fcAux n k + fibI (k + 1) * fibI (n - (k + 1))
let fc := fun (n : Nat) => fcAux n n
∀ (n : Nat), fc (n + 2) - fc (n + 1) - fc n = fibI (n + 1)`,
		},
		{
			name: "rc_stirling2_basis",
			stmt: `let rec st2 : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => st2 n k + (Int.ofNat (k + 1)) * st2 n (k + 1)
let rec ff : Int → Nat → Int
  | _, 0 => 1
  | x, k + 1 => ff x k * (x - Int.ofNat k)
let rec bSum : Nat → Nat → Int → Int
  | n, 0, x => st2 n 0 * ff x 0
  | n, k + 1, x => bSum n k x + st2 n (k + 1) * ff x (k + 1)
∀ (n : Nat) (x : Int), bSum n n x = x ^ n`,
		},
		{
			name: "rc_eulerian_row_sum",
			stmt: `let rec eul : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eul n (k + 1) + (n - k) * eul n k
let rec rSum : Nat → Nat → Nat
  | n, 0 => eul n 0
  | n, k + 1 => rSum n k + eul n (k + 1)
let rec fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n
∀ (n : Nat), rSum n n = fac n`,
		},
		{
			name: "rc_binom_alt_orthogonality",
			stmt: `let rec bnmI : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => bnmI n k + bnmI n (k + 1)
let rec aSum : Nat → Nat → Int
  | n, 0 => bnmI n 0
  | n, k + 1 => aSum n k + (if (k + 1) % 2 == 0 then 1 else -1) * bnmI n (k + 1)
∀ (n : Nat), aSum (n + 1) (n + 1) = 0`,
		},
		{
			name: "rc_delannoy_parity_sym",
			stmt: `let rec dln : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, n + 1 => dln m (n + 1) + dln (m + 1) n + dln m n
∀ (m n : Nat), dln m n % 2 = 1 ∧ dln m n = dln n m ∧ dln m n ≥ m * n + 1`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			norm := normalizeBenchmarkStatement(tc.stmt)
			tac, ok := SynthesizeRecurrenceProof(norm)
			if !ok {
				t.Fatalf("SynthesizeRecurrenceProof declined %s", tc.name)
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
}

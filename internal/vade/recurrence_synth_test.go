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

package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// primeNTSynthTestProposer wraps SynthesizePrimeNTProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type primeNTSynthTestProposer struct{}

func (primeNTSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizePrimeNTProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizePrimeNTProof declined %q", conj.Statement)
	}
	return body, nil
}

func TestPrimeNTSynthesizerProvesAllSixEnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// ====================================================================
		// Engine 1: Extended Euclidean Bézout Identity over Int
		// ====================================================================
		{
			name:   "a40_nt_bezout_int",
			domain: "deep_number_theory",
			stmt:   "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)",
		},
		{
			name:   "pn_e1_bezout_coprime_commuted",
			domain: "deep_number_theory",
			stmt:   "∀ m n : Nat, Nat.gcd m n = 1 → ∃ u v : Int, u * (m : Int) + v * (n : Int) = 1",
		},
		{
			name:   "pn_e1_bezout_diophantine_reordered_minus",
			domain: "deep_number_theory",
			stmt:   "∀ c b a : Nat, Nat.gcd a b ∣ c → ∃ y x : Int, (a : Int) * x - (b : Int) * y = (c : Int)",
		},

		// ====================================================================
		// Engine 2: Universal Prime Binomial, Freshman's Dream & Fermat's Little
		// ====================================================================
		{
			name:   "a40_prime_fermat_little_gen",
			domain: "deep_descent_primes",
			stmt:   "∀ p a : Nat, NoetherPrime p → (a ^ p) % p = a % p",
		},
		{
			name:   "pn_e2_fermat_dvd_reordered",
			domain: "deep_descent_primes",
			stmt:   "∀ a p : Nat, NoetherPrime p → p ∣ a ^ p - a",
		},
		{
			name:   "pn_e2_fermat_coprime_not_dvd",
			domain: "deep_descent_primes",
			stmt:   "∀ p a : Nat, NoetherPrime p → ¬(p ∣ a) → (a ^ (p - 1)) % p = 1",
		},
		{
			name:   "pn_e2_fermat_coprime_mod_ne0_reordered",
			domain: "deep_descent_primes",
			stmt:   "∀ x q : Nat, x % q ≠ 0 → NoetherPrime q → (x ^ (q - 1)) % q = 1",
		},
		{
			name:   "pn_e2_freshman_dream",
			domain: "deep_descent_primes",
			stmt:   "∀ p a b : Nat, NoetherPrime p → ((a + b) ^ p) % p = (a ^ p + b ^ p) % p",
		},
		{
			name:   "pn_e2_prime_dvd_choose_reordered",
			domain: "deep_descent_primes",
			stmt:   "∀ k p : Nat, k < p → 0 < k → NoetherPrime p → p ∣ noetherChoose p k",
		},
		{
			name:   "pn_e2_hygiene_prefix_collision",
			domain: "deep_descent_primes",
			stmt:   "∀ _pn_p _pn_a : Nat, NoetherPrime _pn_p → (_pn_a ^ _pn_p) % _pn_p = _pn_a % _pn_p",
		},

		// ====================================================================
		// Engine 3: Wilson's Theorem
		// ====================================================================
		{
			name:   "a40_prime_wilson_gen",
			domain: "deep_descent_primes",
			stmt:   "∀ p : Nat, NoetherPrime p → (noetherFact (p - 1) + 1) % p = 0",
		},
		{
			name:   "pn_e3_wilson_dvd",
			domain: "deep_descent_primes",
			stmt:   "∀ q : Nat, NoetherPrime q → q ∣ noetherFact (q - 1) + 1",
		},
		{
			name:   "pn_e3_wilson_mod_pm1",
			domain: "deep_descent_primes",
			stmt:   "∀ q : Nat, NoetherPrime q → noetherFact (q - 1) % q = q - 1",
		},

		// ====================================================================
		// Engine 4: Arbitrary Prime p ≡ 3 (mod 4) Sum-of-Two-Squares Descent
		// ====================================================================
		{
			name:   "a40_nt_sum_two_sq_prime3mod4",
			domain: "deep_number_theory",
			stmt:   "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
		},
		{
			name:   "pn_e4_sum_two_sq_prime_sq_dvd_reordered",
			domain: "deep_number_theory",
			stmt:   "∀ b a q : Nat, q ∣ a ^ 2 + b ^ 2 → q % 4 = 3 → NoetherPrime q → q ^ 2 ∣ a ^ 2 + b ^ 2",
		},
		{
			name:   "pn_e4_sum_two_sq_int",
			domain: "deep_number_theory",
			stmt:   "∀ (q : Nat) (x y : Int), NoetherPrime q → q % 4 = 3 → (q : Int) ∣ x ^ 2 + y ^ 2 → (q : Int) ∣ x ∧ (q : Int) ∣ y",
		},

		// ====================================================================
		// Engine 5: Infinitely Many Primes in Residue Classes
		// ====================================================================
		{
			name:   "a40_nt_inf_primes_mod4_eq3",
			domain: "deep_number_theory",
			stmt:   "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3",
		},
		{
			name:   "pn_e5_inf_primes_mod6_eq5",
			domain: "deep_number_theory",
			stmt:   "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 6 = 5",
		},
		{
			name:   "pn_e5_inf_primes_mod3_eq2_le_reordered",
			domain: "deep_number_theory",
			stmt:   "∀ m : Nat, ∃ q : Nat, NoetherPrime q ∧ q % 3 = 2 ∧ m ≤ q",
		},
		{
			name:   "pn_e5_inf_primes_mod4_eq1",
			domain: "deep_number_theory",
			stmt:   "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 1",
		},
		{
			name:   "pn_e5_euclid_inf_primes",
			domain: "deep_number_theory",
			stmt:   "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p",
		},

		// ====================================================================
		// Engine 6: Multi-Prime Power Difference CRT
		// ====================================================================
		{
			name:   "a40_nt_prime_sq_diff_dvd24",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
		},
		{
			name:   "pn_e6_prime_pow4_diff_dvd240",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 7 ≤ p → 7 ≤ q → (240 : Int) ∣ ((p : Int) ^ 4 - (q : Int) ^ 4)",
		},
		{
			name:   "pn_e6_prime_sq_diff_nat_dvd12",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → 12 ∣ (p ^ 2 - q ^ 2)",
		},
		{
			name:   "pn_e6_prime_pow6_diff_dvd504",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 11 ≤ p → 11 ≤ q → (504 : Int) ∣ ((p : Int) ^ 6 - (q : Int) ^ 6)",
		},
		{
			name:   "pn_e6_prime_sq_mod_eq_exclusions",
			domain: "deep_number_theory",
			stmt:   "∀ q p : Nat, NoetherPrime p → NoetherPrime q → p ≠ 2 → p ≠ 3 → q ≠ 2 → q ≠ 3 → (p ^ 2) % 24 = (q ^ 2) % 24",
		},
		{
			name:   "pn_e6_single_prime_sq_mod24",
			domain: "deep_number_theory",
			stmt:   "∀ p : Nat, NoetherPrime p → 5 ≤ p → (p ^ 2) % 24 = 1",
		},
		{
			name:   "pn_e2_fermat_coprime_range_dvd",
			domain: "deep_descent_primes",
			stmt:   "∀ p a : Nat, NoetherPrime p → 0 < a → a < p → p ∣ a ^ (p - 1) - 1",
		},
		{
			name:   "pn_e3_wilson_int_dvd",
			domain: "deep_descent_primes",
			stmt:   "∀ p : Nat, NoetherPrime p → (p : Int) ∣ ((noetherFact (p - 1) : Int) + 1)",
		},
		{
			name:   "pn_e6_strict_bound_crt24",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 3 < p → 3 < q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
		},
		{
			name:   "pn_e6_single_prime_int_dvd24",
			domain: "deep_number_theory",
			stmt:   "∀ p : Nat, NoetherPrime p → 5 ≤ p → (24 : Int) ∣ ((p : Int) ^ 2 - 1)",
		},
		{
			name:   "pn_e4_sum_two_sq_mod_zero_reversed",
			domain: "deep_number_theory",
			stmt:   "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → 0 = (a ^ 2 + b ^ 2) % p → p ∣ a ∧ p ∣ b",
		},
		{
			name:   "pn_e6_prime_sq_diff_neg_int_dvd24",
			domain: "deep_number_theory",
			stmt:   "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (-24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizePrimeNTProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizePrimeNTProof to synthesize proof for %q", tc.stmt)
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
			}, NewLemmaLibrary(), primeNTSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynthesized proof:\n%s", out, synth)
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

func TestPrimeNTSynthesizerRejectsFalseClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		// Engine 1 false claims
		{"false_bezout_missing_coprime", "∀ a b : Nat, ∃ x y : Int, x * (a : Int) + y * (b : Int) = 1"},
		{"false_bezout_over_nat", "∀ a b : Nat, ∃ x y : Nat, Nat.gcd a b = x * a + y * b"},
		{"false_bezout_gcd2_eq1", "∀ a b : Nat, Nat.gcd a b = 2 → ∃ x y : Int, x * (a : Int) + y * (b : Int) = 1"},
		{"false_bezout_shadowed_ex_rhs", "∀ (a b : Nat) (x : Int), Nat.gcd a b = 1 → ∃ x y : Int, x * (a : Int) + y * (b : Int) = x"},

		// Engine 2 false claims
		{"false_fermat_no_prime", "∀ p a : Nat, 2 ≤ p → (a ^ p) % p = a % p"},
		{"false_fermat_wrong_exp", "∀ p a : Nat, NoetherPrime p → (a ^ (p - 1)) % p = a % p"},
		{"false_fermat_coprime_missing_hyp", "∀ p a : Nat, NoetherPrime p → (a ^ (p - 1)) % p = 1"},
		{"false_freshman_no_prime", "∀ p a b : Nat, ((a + b) ^ p) % p = (a ^ p + b ^ p) % p"},
		{"false_choose_missing_lower", "∀ p k : Nat, NoetherPrime p → k < p → p ∣ noetherChoose p k"},
		{"false_choose_missing_upper", "∀ p k : Nat, NoetherPrime p → 0 < k → p ∣ noetherChoose p k"},

		// Engine 3 false claims
		{"false_wilson_no_prime", "∀ p : Nat, 2 ≤ p → (noetherFact (p - 1) + 1) % p = 0"},
		{"false_wilson_wrong_sign", "∀ p : Nat, NoetherPrime p → (noetherFact (p - 1) - 1) % p = 0"},

		// Engine 4 false claims
		{"false_two_sq_mod4_eq1", "∀ p a b : Nat, NoetherPrime p → p % 4 = 1 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b"},
		{"false_two_sq_no_mod4", "∀ p a b : Nat, NoetherPrime p → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b"},
		{"false_two_sq_cube_dvd", "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 3 ∣ a ^ 2 + b ^ 2"},

		// Engine 5 false claims (non-coprime residue classes & shadowed binder!)
		{"false_inf_primes_mod4_eq0", "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 0"},
		{"false_inf_primes_mod4_eq2", "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 2"},
		{"false_inf_primes_mod6_eq2", "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 6 = 2"},
		{"false_inf_primes_mod6_eq3", "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 6 = 3"},
		{"false_inf_primes_mod6_eq4", "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 6 = 4"},
		{"false_inf_primes_shadowed_binder", "∀ n : Nat, ∃ n : Nat, n < n ∧ NoetherPrime n ∧ n % 4 = 3"},

		// Engine 6 false claims
		{"false_crt_bound3_dvd24", "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 3 ≤ p → 3 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)"},
		{"false_crt_dvd48_sq", "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (48 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)"},
		{"false_crt_cube_dvd24", "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 3 - (q : Int) ^ 3)"},
		{"false_crt_missing_prime_q", "∀ p q : Nat, NoetherPrime p → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)"},
		{"false_crt_neg_bare_nat_dvd", "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → -24 ∣ (p ^ 2 - q ^ 2)"},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizePrimeNTProof(tc.stmt); ok {
				t.Fatalf("SynthesizePrimeNTProof must NOT emit proof for %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}

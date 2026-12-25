package vade

// Master50BenchmarkSuite returns the 50-problem Stair 23 Master Multi-Domain
// Benchmark Suite in pure core Lean 4 (zero Mathlib) spanning all 10 Noether
// domains:
//   - 30 Olympiad30 problems (10 number_theory, 8 int_divisibility, 7 inequalities, 5 traps)
//   -  5 Primes & Factorials theorems (NoetherPrime, noetherFact, Euclid, p^2 ≡ 1 mod 24)
//   -  5 Finite Sums & Pigeonhole theorems (noetherSum, Gauss, odds, factorial sum, Pigeonhole)
//   -  5 Combinatorics & Recurrences theorems (noetherChoose, 2^n row sum, Hockey-Stick, Fibonacci)
//   -  5 Additional Combinatorial / Recurrence / Signed False Traps (0 AI calls)
func Master50BenchmarkSuite() []BenchmarkCase {
	base := Olympiad30BenchmarkSuite()
	extra := []BenchmarkCase{
		// Primes & Factorials (5)
		{Conjecture: LeanConjecture{Name: "m50_prime_two", Statement: "NoetherPrime 2", Domain: "primes"}},
		{Conjecture: LeanConjecture{Name: "m50_prime_three", Statement: "NoetherPrime 3", Domain: "primes"}},
		{Conjecture: LeanConjecture{Name: "m50_exists_prime_dvd", Statement: "∀ n : Nat, 2 ≤ n → ∃ p : Nat, NoetherPrime p ∧ p ∣ n", Domain: "primes"}},
		{Conjecture: LeanConjecture{Name: "m50_euclid_inf_primes", Statement: "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p", Domain: "primes"}},
		{Conjecture: LeanConjecture{Name: "m50_prime_sq_mod24", Statement: "∀ p : Nat, NoetherPrime p → 5 ≤ p → (p * p) % 24 = 1", Domain: "primes"}},

		// Finite Sums & Pigeonhole (5)
		{Conjecture: LeanConjecture{Name: "m50_sum_odds", Statement: "∀ n : Nat, noetherSum (fun k => 2 * k + 1) n = n * n", Domain: "sums_pigeonhole"}},
		{Conjecture: LeanConjecture{Name: "m50_gauss_sum", Statement: "∀ n : Nat, 2 * noetherSum (fun k => k) (n + 1) = n * (n + 1)", Domain: "sums_pigeonhole"}},
		{Conjecture: LeanConjecture{Name: "m50_sum_mul_fact", Statement: "∀ n : Nat, noetherSum (fun k => k * noetherFact k) n + 1 = noetherFact n", Domain: "sums_pigeonhole"}},
		{Conjecture: LeanConjecture{Name: "m50_pigeonhole_sum", Statement: "∀ (f : Nat → Nat) (n c : Nat), n * c < noetherSum f n → ∃ k : Nat, k < n ∧ c < f k", Domain: "sums_pigeonhole"}},
		{Conjecture: LeanConjecture{Name: "m50_sum_const", Statement: "∀ c n : Nat, noetherSum (fun _ => c) n = n * c", Domain: "sums_pigeonhole"}},

		// Combinatorics & Recurrences (5)
		{Conjecture: LeanConjecture{Name: "m50_sum_choose_pow2", Statement: "∀ n : Nat, noetherSum (fun k => noetherChoose n k) (n + 1) = 2 ^ n", Domain: "comb_recurrences"}},
		{Conjecture: LeanConjecture{Name: "m50_hockey_stick", Statement: "∀ r n : Nat, noetherSum (fun k => noetherChoose (k + r) r) (n + 1) = noetherChoose (n + r + 1) (r + 1)", Domain: "comb_recurrences"}},
		{Conjecture: LeanConjecture{Name: "m50_fib_sum", Statement: "∀ n : Nat, noetherSum noetherFib (n + 1) + 1 = noetherFib (n + 2)", Domain: "comb_recurrences"}},
		{Conjecture: LeanConjecture{Name: "m50_fib_coprime", Statement: "∀ n : Nat, Nat.gcd (noetherFib n) (noetherFib (n + 1)) = 1", Domain: "comb_recurrences"}},
		{Conjecture: LeanConjecture{Name: "m50_fib_add", Statement: "∀ m n : Nat, noetherFib (m + n + 1) = noetherFib (m + 1) * noetherFib (n + 1) + noetherFib m * noetherFib n", Domain: "comb_recurrences"}},

		// Additional Multi-Domain False Traps (5) — Fib/Fact/Choose/Int, 0 AI calls
		{Conjecture: LeanConjecture{Name: "m50_trap_fib_double", Statement: "∀ n : Nat, noetherFib (n + 1) = 2 * noetherFib n", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "m50_trap_fact_le_pow2", Statement: "∀ n : Nat, noetherFact n ≤ 2 ^ n", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "m50_trap_choose_central_pow2", Statement: "∀ n : Nat, noetherChoose (2 * n) n = 2 ^ n", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "m50_trap_fib_sq_eq_next", Statement: "∀ n : Nat, noetherFib n * noetherFib n = noetherFib (n + 1)", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "m50_trap_int_sq_ge_cube", Statement: "∀ a : Int, a * a * a ≤ a * a", Domain: "false_traps"}, ExpectRefuted: true},
	}
	return append(base, extra...)
}

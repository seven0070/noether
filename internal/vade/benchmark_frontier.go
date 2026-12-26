package vade

// Frontier30Benchmark returns the 30-problem Stair 30 Frontier30 Hard Olympiad
// & Research Benchmark Suite in pure core Lean 4 (zero Mathlib) with zero
// statement overlap with Master50BenchmarkSuite() and NoetherPrelude():
//   - 4 Exponential & Factorial Induction theorems (exp_induction)
//   - 4 Hard Olympiad Inequalities (hard_inequalities: Nesbitt, cyclic cubic, 4-var AM-GM, 4-var Int SOS)
//   - 4 Hard Number Theory / CRT / Diophantine / Prime-Power Lift theorems (hard_number_theory)
//   - 4 Hard Primes, GCD & Infinite Descent theorems (hard_primes_gcd)
//   - 4 Nonlinear Algebraic Identities (hard_algebra_identities)
//   - 4 Hard Combinatorics, Recurrences & Extremal Graph theorems (hard_combinatorics_graphs)
//   - 6 Subtle False Traps across Nat and signed Int (false_traps, 0 AI calls)
func Frontier30Benchmark() []BenchmarkCase {
	return []BenchmarkCase{
		// Exponential & Factorial Induction (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_exp_cube_lt_pow2",
			Statement: "∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n",
			Domain:    "exp_induction",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_exp_pow3_lt_fact",
			Statement: "∀ n : Nat, 7 ≤ n → 3 ^ n < noetherFact n",
			Domain:    "exp_induction",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_exp_bernoulli_quad",
			Statement: "∀ n x : Nat, 2 + 2 * n * x + n * (n - 1) * x * x ≤ 2 * (1 + x) ^ n",
			Domain:    "exp_induction",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_exp_quad_lt_pow3",
			Statement: "∀ n : Nat, 3 ≤ n → n * n + 3 * n + 1 < 3 ^ n",
			Domain:    "exp_induction",
		}},

		// Hard Olympiad Inequalities (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_ineq_nesbitt_nat",
			Statement: "∀ a b c : Nat, 3 * (b + c) * (c + a) * (a + b) ≤ 2 * (a * (c + a) * (a + b) + b * (a + b) * (b + c) + c * (b + c) * (c + a))",
			Domain:    "hard_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_ineq_cyclic_cubic_nat",
			Statement: "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3",
			Domain:    "hard_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_ineq_am_gm4_nat",
			Statement: "∀ a b c d : Nat, 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",
			Domain:    "hard_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_ineq_quad4_sym_int",
			Statement: "∀ a b c d : Int, 2 * (a * b + a * c + a * d + b * c + b * d + c * d) ≤ 3 * (a * a + b * b + c * c + d * d)",
			Domain:    "hard_inequalities",
		}},

		// Hard Number Theory, CRT, Diophantine Obstructions & Prime-Power Lifts (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_nt_poly_dvd240_int",
			Statement: "∀ n : Int, (240 : Int) ∣ n * (n ^ 4 - 1) * (n ^ 2 - 4)",
			Domain:    "hard_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_nt_fermat_dvd42_int",
			Statement: "∀ n : Int, (42 : Int) ∣ n ^ 7 - n",
			Domain:    "hard_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_nt_three_cubes_mod9_int",
			Statement: "∀ a b c k : Int, a ^ 3 + b ^ 3 + c ^ 3 ≠ 9 * k + 4",
			Domain:    "hard_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_nt_three_fourth_lift625_nat",
			Statement: "∀ a b c : Nat, 5 ∣ a ^ 4 + b ^ 4 + c ^ 4 → 625 ∣ a ^ 4 + b ^ 4 + c ^ 4",
			Domain:    "hard_number_theory",
		}},

		// Hard Primes, GCD & Infinite Descent (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_gcd_imo1959_p1",
			Statement: "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1",
			Domain:    "hard_primes_gcd",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_gcd_sq_dvd_quad",
			Statement: "∀ a b : Nat, Nat.gcd a b * Nat.gcd a b ∣ (a * a + 3 * a * b + b * b)",
			Domain:    "hard_primes_gcd",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_prime_pow4_mod240",
			Statement: "∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 4) % 240 = 1",
			Domain:    "hard_primes_gcd",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_prime_cbrt_irrational",
			Statement: "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0",
			Domain:    "hard_primes_gcd",
		}},

		// Nonlinear Algebraic Identities (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_alg_lagrange_3d_int",
			Statement: "∀ a b c d e f : Int, (a * a + b * b + c * c) * (d * d + e * e + f * f) = (a * d + b * e + c * f) * (a * d + b * e + c * f) + (a * e - b * d) * (a * e - b * d) + (a * f - c * d) * (a * f - c * d) + (b * f - c * e) * (b * f - c * e)",
			Domain:    "hard_algebra_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_alg_sophie_germain_int",
			Statement: "∀ a b : Int, a ^ 4 + 4 * b ^ 4 = (a * a + 2 * b * b + 2 * a * b) * (a * a + 2 * b * b - 2 * a * b)",
			Domain:    "hard_algebra_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_alg_euler_cubes_int",
			Statement: "∀ a b c : Int, 2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) = (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a))",
			Domain:    "hard_algebra_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_alg_sym_cube_sum_nat",
			Statement: "∀ a b c : Nat, (a + b + c) ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 + 3 * (a + b) * (b + c) * (c + a)",
			Domain:    "hard_algebra_identities",
		}},

		// Hard Combinatorics, Recurrences & Extremal Graph Theory (4)
		{Conjecture: LeanConjecture{
			Name:      "f30_comb_fib_sq_sum",
			Statement: "∀ n : Nat, noetherSum (fun k => noetherFib k * noetherFib k) (n + 1) = noetherFib n * noetherFib (n + 1)",
			Domain:    "hard_combinatorics_graphs",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_comb_fib_div",
			Statement: "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)",
			Domain:    "hard_combinatorics_graphs",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_comb_vandermonde",
			Statement: "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) = noetherChoose (m + n) r",
			Domain:    "hard_combinatorics_graphs",
		}},
		{Conjecture: LeanConjecture{
			Name:      "f30_graph_mantel",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 2 * noetherDegSum adj n ≤ n * n",
			Domain:    "hard_combinatorics_graphs",
		}},

		// Subtle False Traps (6) — must be caught & Lean-refuted with 0 AI calls
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_sq_lt_pow2_from4",
				Statement: "∀ n : Nat, 4 ≤ n → n * n < 2 ^ n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_cube_lt_pow2_from9",
				Statement: "∀ n : Nat, 9 ≤ n → n ^ 3 < 2 ^ n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_cyclic_cubic_asym",
				Statement: "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a * b * b + b * c * c + c * a * a",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_legendre_prime_poly",
				Statement: "∀ n : Nat, NoetherPrime (2 * n * n + 29)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_am_gm4_strict",
				Statement: "∀ a b c d : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 4 * a * b * c * d + 1 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "f30_trap_int_cube_sub_mod8",
				Statement: "∀ n : Int, (n ^ 3 - n) % 8 = 0",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
	}
}

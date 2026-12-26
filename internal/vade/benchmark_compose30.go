package vade

// Compose30Benchmark returns the 30-problem Stair 34 Compose30 Multi-Step
// Cross-Engine Composition Benchmark Suite in pure core Lean 4 (zero Mathlib)
// with zero statement or name overlap with Master50BenchmarkSuite(),
// Frontier30Benchmark(), Apex40Benchmark(), Olympiad30BenchmarkSuite(),
// FrontierBenchmarkSuite(), IntBenchmarkSuite(), and NoetherPrelude():
//   - 4 Cross-Domain Conjunction theorems (cross_domain_conj)
//   - 4 Infinite Descent Consequence theorems (descent_consequence)
//   - 4 Prime-Field & Divisibility Lifting theorems (prime_div_lifting)
//   - 4 Combinatorial & Fibonacci Sum Chaining theorems (comb_sum_chaining)
//   - 4 Fibonacci, GCD & Geometric Divisibility Bridge theorems (fib_gcd_div_bridge)
//   - 4 Cross-Engine Transitive / Additive Inequality Chain theorems (ineq_transitivity_chain)
//   - 6 Subtle Multi-Step False Traps (false_traps, 0 AI calls)
func Compose30Benchmark() []BenchmarkCase {
	return []BenchmarkCase{
		// 1. Cross-Domain Conjunctions (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_conj_prime240_and_exp_cube",
			Statement: "∀ p n : Nat, NoetherPrime p → 7 ≤ p → 10 ≤ n → (p ^ 4) % 240 = 1 ∧ n ^ 3 < 2 ^ n",
			Domain:    "cross_domain_conj",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_conj_turan_and_maxdeg",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 0 < n → 2 * noetherDegSum adj n ≤ n * n ∧ (∃ u : Nat, u < n ∧ noetherDegSum adj n ≤ n * noetherDeg adj n u)",
			Domain:    "cross_domain_conj",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_conj_pell_and_amgm3",
			Statement: "∀ (x y : Int) (a b c : Nat), x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1 ∧ 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3",
			Domain:    "cross_domain_conj",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_conj_imo1959_and_fermat42",
			Statement: "∀ (n : Nat) (m : Int), Nat.gcd (21 * n + 4) (14 * n + 3) = 1 ∧ (42 : Int) ∣ m ^ 7 - m",
			Domain:    "cross_domain_conj",
		}},

		// 2. Infinite Descent Consequences (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_desc_sqrt6_cube_sum",
			Statement: "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a ^ 3 + b ^ 3 = 0",
			Domain:    "descent_consequence",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_desc_ternary3_linear_zero",
			Statement: "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a ^ 2 + b * c + c ^ 2 = 0",
			Domain:    "descent_consequence",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_desc_cbrt_prime_fib_zero",
			Statement: "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → noetherFib a + noetherFib b = 0",
			Domain:    "descent_consequence",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_desc_sqrt_prime_prod_zero",
			Statement: "∀ p a b : Nat, NoetherPrime p → a ^ 2 = p * b ^ 2 → a * a + 5 * a * b + b * b = 0",
			Domain:    "descent_consequence",
		}},

		// 3. Prime-Field & Divisibility Lifting (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_lift_two_sq_quad_form",
			Statement: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ a ^ 2 + 5 * a * b + 7 * b ^ 2",
			Domain:    "prime_div_lifting",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_lift_fermat_poly_mul",
			Statement: "∀ p a : Nat, NoetherPrime p → p ∣ (a ^ p - a) * (a ^ 2 + 1)",
			Domain:    "prime_div_lifting",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_lift_prime_pow4_diff_mul240",
			Statement: "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 7 ≤ p → 7 ≤ q → (240 : Int) ∣ (((p : Int) ^ 4 - (q : Int) ^ 4) * ((p : Int) + (q : Int)))",
			Domain:    "prime_div_lifting",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_lift_prime_sq_quartic_dvd24",
			Statement: "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 4 - (q : Int) ^ 4)",
			Domain:    "prime_div_lifting",
		}},

		// 4. Combinatorial & Fibonacci Sum Chaining (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_sum_weighted_plus_row",
			Statement: "∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) + noetherSum (fun k => noetherChoose n k) (n + 1) = (n + 1) * 2 ^ n",
			Domain:    "comb_sum_chaining",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_sum_fib_sq_plus_linear",
			Statement: "∀ n : Nat, noetherSum (fun k => noetherFib k * noetherFib k) (n + 1) + noetherSum (fun k => 2 * k + 1) n = noetherFib n * noetherFib (n + 1) + n * n",
			Domain:    "comb_sum_chaining",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_sum_two_row_sums",
			Statement: "∀ m n : Nat, noetherSum (fun k => noetherChoose m k) (m + 1) + noetherSum (fun k => noetherChoose n k) (n + 1) = 2 ^ m + 2 ^ n",
			Domain:    "comb_sum_chaining",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_sum_vandermonde_plus_row",
			Statement: "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) + noetherSum (fun k => noetherChoose r k) (r + 1) = noetherChoose (m + n) r + 2 ^ r",
			Domain:    "comb_sum_chaining",
		}},

		// 5. Fibonacci, GCD & Geometric Divisibility Bridges (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_bridge_fib_sum_div",
			Statement: "∀ m n k : Nat, noetherFib m ∣ noetherFib (m * n) + noetherFib (m * k)",
			Domain:    "fib_gcd_div_bridge",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_bridge_fib_gcd_dvd_sum",
			Statement: "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) ∣ noetherFib (m + n)",
			Domain:    "fib_gcd_div_bridge",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_bridge_geom_div_prod",
			Statement: "∀ (a b : Int) (n : Nat), (a - b) ∣ ((a ^ n - b ^ n) * (a + b) + (a - b) * b ^ n)",
			Domain:    "fib_gcd_div_bridge",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_bridge_mersenne_sum_div",
			Statement: "∀ a b c : Nat, (2 ^ a - 1) ∣ (2 ^ (a * b) - 1) + (2 ^ (a * c) - 1)",
			Domain:    "fib_gcd_div_bridge",
		}},

		// 6. Cross-Engine Transitive / Additive Inequality Chains (4)
		{Conjecture: LeanConjecture{
			Name:      "c30_trans_sq_bernoulli_sum",
			Statement: "∀ n x : Nat, 5 ≤ n → n * n + 1 + n * x < 2 ^ n + (1 + x) ^ n",
			Domain:    "ineq_transitivity_chain",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_trans_amgm3_sq_pow2",
			Statement: "∀ a b c n : Nat, 5 ≤ n → 3 * a * b * c + n * n < a ^ 3 + b ^ 3 + c ^ 3 + 2 ^ n",
			Domain:    "ineq_transitivity_chain",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_trans_amgm4_cube_pow2",
			Statement: "∀ a b c d n : Nat, 10 ≤ n → 4 * a * b * c * d + n ^ 3 < a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + 2 ^ n",
			Domain:    "ineq_transitivity_chain",
		}},
		{Conjecture: LeanConjecture{
			Name:      "c30_trans_cyclic_bernoulli",
			Statement: "∀ a b c n x : Nat, a * a * b + b * b * c + c * c * a + 1 + n * x ≤ a ^ 3 + b ^ 3 + c ^ 3 + (1 + x) ^ n",
			Domain:    "ineq_transitivity_chain",
		}},

		// 7. Subtle Multi-Step False Traps (6) — must be caught & Lean-refuted with 0 AI calls
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_conj_prime240_and_exp_cube9",
				Statement: "∀ p n : Nat, NoetherPrime p → 7 ≤ p → 9 ≤ n → (p ^ 4) % 240 = 1 ∧ n ^ 3 < 2 ^ n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_desc_sqrt6_plus1_zero",
				Statement: "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a ^ 3 + b ^ 3 + 1 = 0",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_lift_two_sq_mod4_eq1",
				Statement: "∀ p a b : Nat, NoetherPrime p → p % 4 = 1 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ a ^ 2 + 5 * a * b + 7 * b ^ 2",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_trans_sq_bernoulli_from4",
				Statement: "∀ n x : Nat, 4 ≤ n → n * n + 1 + n * x < 2 ^ n + (1 + x) ^ n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_bridge_fib_gcd_dvd_shift",
				Statement: "∀ m n : Nat, 1 ≤ m → 1 ≤ n → Nat.gcd (noetherFib m) (noetherFib n) ∣ noetherFib (m + n + 1)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "c30_trap_bridge_mersenne_sum_shift",
				Statement: "∀ a b c : Nat, 1 ≤ a → (2 ^ a - 1) ∣ (2 ^ (a * b) - 1) + (2 ^ (a + c) - 1)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
	}
}

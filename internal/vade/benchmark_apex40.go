package vade

// Apex40Benchmark returns the 40-problem Stair 32 Apex40 Putnam / IMO / Research
// Benchmark Suite in pure core Lean 4 (zero Mathlib) with zero statement or name
// overlap with Master50BenchmarkSuite(), Frontier30Benchmark(),
// Olympiad30BenchmarkSuite(), FrontierBenchmarkSuite(), IntBenchmarkSuite(),
// and NoetherPrelude():
//   - 4 Pell Equations & Multiplicative Norm Diophantine theorems (pell_diophantine)
//   - 4 Order Theory, Discrete IVT & Pigeonhole theorems (order_pigeonhole)
//   - 4 Geometric, Odd-Power & Mersenne Divisibility theorems (geometric_divisibility)
//   - 4 Deep Infinite Descent & Universal Prime theorems (deep_descent_primes)
//   - 4 Extremal Graph Theory & Ramsey theorems (extremal_graph_ramsey)
//   - 4 Hard Inequalities v2 (5-var AM-GM, 3D Cauchy-Schwarz, weighted cubic, deg-2 Schur) (hard_inequalities_v2)
//   - 4 Deep Combinatorics & Recurrence theorems (Fibonacci GCD, Cassini, weighted binomial, Pascal absorption) (deep_combinatorics)
//   - 4 Deep Number Theory theorems (prime-square diff mod 24, primes ≡ 3 mod 4, Bézout, sum of 2 squares descent) (deep_number_theory)
//   - 8 Subtle False Traps across Nat, signed Int, primes, polynomials, thresholds, inequalities, Fibonacci & factorial (false_traps, 0 AI calls)
func Apex40Benchmark() []BenchmarkCase {
	return []BenchmarkCase{
		// 1. Pell Equations & Diophantine Norms (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_pell_step_invariance",
			Statement: "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1",
			Domain:    "pell_diophantine",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_pell_norm_doubling",
			Statement: "∀ d x y : Int, x ^ 2 - d * y ^ 2 = 1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1",
			Domain:    "pell_diophantine",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_pell_brahmagupta_norm",
			Statement: "∀ d x y u v : Int, (x ^ 2 - d * y ^ 2) * (u ^ 2 - d * v ^ 2) = (x * u + d * y * v) ^ 2 - d * (x * v + y * u) ^ 2",
			Domain:    "pell_diophantine",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_pell_neg_mod4_obstruction",
			Statement: "∀ x y : Int, x ^ 2 - 3 * y ^ 2 ≠ -1",
			Domain:    "pell_diophantine",
		}},

		// 2. Order Theory, Discrete IVT & Pigeonhole (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_order_strict_mono_lower",
			Statement: "∀ (f : Nat → Nat), (∀ a b : Nat, a < b → f a < f b) → ∀ n : Nat, n ≤ f n",
			Domain:    "order_pigeonhole",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_order_discrete_ivt",
			Statement: "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = true → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
			Domain:    "order_pigeonhole",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_order_dirichlet_pigeonhole",
			Statement: "∀ (f : Nat → Nat) (n : Nat), (∀ i : Nat, i < n + 1 → f i < n) → ∃ i j : Nat, i < j ∧ j < n + 1 ∧ f i = f j",
			Domain:    "order_pigeonhole",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_order_above_average_exists",
			Statement: "∀ (f : Nat → Nat) (n : Nat), 0 < n → ∃ i : Nat, i < n ∧ noetherSum f n ≤ n * f i",
			Domain:    "order_pigeonhole",
		}},

		// 3. Geometric, Odd-Power & Mersenne Divisibility (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_geom_poly_factor_int",
			Statement: "∀ (a b : Int) (n : Nat), (a - b) ∣ (a ^ n - b ^ n)",
			Domain:    "geometric_divisibility",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_geom_odd_power_sum_int",
			Statement: "∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n + 1) + b ^ (2 * n + 1))",
			Domain:    "geometric_divisibility",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_geom_mersenne_dvd_nat",
			Statement: "∀ a b : Nat, (2 ^ a - 1) ∣ (2 ^ (a * b) - 1)",
			Domain:    "geometric_divisibility",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_geom_base_sub1_dvd_nat",
			Statement: "∀ a n : Nat, 1 ≤ a → (a - 1) ∣ (a ^ n - 1)",
			Domain:    "geometric_divisibility",
		}},

		// 4. Deep Infinite Descent & Universal Prime Theorems (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_descent_sqrt6_irrational",
			Statement: "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → a = 0 ∧ b = 0",
			Domain:    "deep_descent_primes",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_descent_ternary_quad_3",
			Statement: "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
			Domain:    "deep_descent_primes",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_prime_fermat_little_gen",
			Statement: "∀ p a : Nat, NoetherPrime p → (a ^ p) % p = a % p",
			Domain:    "deep_descent_primes",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_prime_wilson_gen",
			Statement: "∀ p : Nat, NoetherPrime p → (noetherFact (p - 1) + 1) % p = 0",
			Domain:    "deep_descent_primes",
		}},

		// 5. Extremal Graph Theory & Ramsey Theory (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_graph_turan_k4_free",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 3 * noetherDegSum adj n ≤ 2 * n * n",
			Domain:    "extremal_graph_ramsey",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_graph_ramsey_r33",
			Statement: "∀ (adj : Nat → Nat → Bool), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → ∃ u v w : Nat, u < 6 ∧ v < 6 ∧ w < 6 ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))",
			Domain:    "extremal_graph_ramsey",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_graph_bipartite_edge_cap",
			Statement: "∀ (adj : Nat → Nat → Bool) (col : Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u v : Nat, u < n → v < n → adj u v = true → col u ≠ col v) → 2 * noetherDegSum adj n ≤ n * n",
			Domain:    "extremal_graph_ramsey",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_graph_max_deg_ge_avg",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), 0 < n → ∃ u : Nat, u < n ∧ noetherDegSum adj n ≤ n * noetherDeg adj n u",
			Domain:    "extremal_graph_ramsey",
		}},

		// 6. Hard Inequalities v2 (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_ineq_am_gm5_nat",
			Statement: "∀ a b c d e : Nat, 5 * a * b * c * d * e ≤ a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5",
			Domain:    "hard_inequalities_v2",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_ineq_cauchy_schwarz_3d_int",
			Statement: "∀ a b c d e f : Int, (a * d + b * e + c * f) ^ 2 ≤ (a * a + b * b + c * c) * (d * d + e * e + f * f)",
			Domain:    "hard_inequalities_v2",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_ineq_weighted_am_gm_cubic",
			Statement: "∀ a b : Nat, 3 * a * a * b ≤ 2 * a ^ 3 + b ^ 3",
			Domain:    "hard_inequalities_v2",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_ineq_schur_deg2_nat",
			Statement: "∀ a b c : Nat, a ^ 3 * (b + c) + b ^ 3 * (c + a) + c ^ 3 * (a + b) ≤ a ^ 4 + b ^ 4 + c ^ 4 + a * b * c * (a + b + c)",
			Domain:    "hard_inequalities_v2",
		}},

		// 7. Deep Combinatorics & Recurrences (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_comb_fib_gcd",
			Statement: "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) = noetherFib (Nat.gcd m n)",
			Domain:    "deep_combinatorics",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_comb_cassini_int",
			Statement: "∀ n : Nat, (noetherFib (n + 2) : Int) * (noetherFib n : Int) - (noetherFib (n + 1) : Int) ^ 2 = (-1 : Int) ^ (n + 1)",
			Domain:    "deep_combinatorics",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_comb_weighted_binom_sum",
			Statement: "∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) = n * 2 ^ n",
			Domain:    "deep_combinatorics",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_comb_pascal_absorption",
			Statement: "∀ n k : Nat, (k + 1) * noetherChoose (n + 1) (k + 1) = (n + 1) * noetherChoose n k",
			Domain:    "deep_combinatorics",
		}},

		// 8. Deep Number Theory (4)
		{Conjecture: LeanConjecture{
			Name:      "a40_nt_prime_sq_diff_dvd24",
			Statement: "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
			Domain:    "deep_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_nt_inf_primes_mod4_eq3",
			Statement: "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3",
			Domain:    "deep_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_nt_bezout_int",
			Statement: "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)",
			Domain:    "deep_number_theory",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_nt_sum_two_sq_prime3mod4",
			Statement: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
			Domain:    "deep_number_theory",
		}},

		// 9. Subtle False Traps (8) — must be caught & Lean-refuted with 0 AI calls
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_euler_prime_poly",
				Statement: "∀ n : Nat, NoetherPrime (n * n + n + 41)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_mersenne_prime_converse",
				Statement: "∀ p : Nat, NoetherPrime p → NoetherPrime (2 ^ p - 1)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_pell_norm_sign_int",
				Statement: "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (x + 2 * y) ^ 2 - 2 * (x + y) ^ 2 = 1",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_pow4_lt_pow2_from16",
				Statement: "∀ n : Nat, 16 ≤ n → n ^ 4 < 2 ^ n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_pow3_lt_fact_from6",
				Statement: "∀ n : Nat, 6 ≤ n → 3 ^ n < noetherFact n",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_schur_deg1_int",
				Statement: "∀ a b c : Int, a * a * (b + c) + b * b * (c + a) + c * c * (a + b) ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_schur_deg2_missing_sum_nat",
				Statement: "∀ a b c : Nat, a ^ 3 * (b + c) + b ^ 3 * (c + a) + c ^ 3 * (a + b) ≤ a ^ 4 + b ^ 4 + c ^ 4 + 3 * a * b * c",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_fib_prime_index",
				Statement: "∀ p : Nat, NoetherPrime p → 3 ≤ p → NoetherPrime (noetherFib p)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
	}
}

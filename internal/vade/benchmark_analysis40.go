package vade

// Analysis40Benchmark returns the 40-problem Stair 39 Analysis40 Benchmark Suite
// in pure core Lean 4.37.1 (zero Mathlib) with zero statement or name overlap
// with Master50BenchmarkSuite(), Frontier30Benchmark(), Apex40Benchmark(),
// Compose30Benchmark(), Universal40Benchmark(), Olympiad30BenchmarkSuite(),
// FrontierBenchmarkSuite(), IntBenchmarkSuite(), and NoetherPrelude():
//   - 10 Epsilon-N / Epsilon-Delta Limits, Continuity & Cauchy (epsilon_limits_cauchy)
//   - 6 Algebraic Derivatives & Convexity over Rat (derivatives_convexity_rat)
//   - 8 Complex / Gaussian Rational & Integer Field Laws (complex_gaussian_field)
//   - 8 BitVec Hardware & Modular Bitwise Algebra (bitvec_hardware_algebra)
//   - 8 Subtle Cross-Domain False Traps (false_traps, ExpectRefuted: true)
func Analysis40Benchmark() []BenchmarkCase {
	return []BenchmarkCase{
		// 1. Epsilon-N / Epsilon-Delta Limits, Continuity & Cauchy (10 True)
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_inv_succ",
			Statement: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) ∧ 1 / ((n : Rat) + 1) < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_three_over_odd",
			Statement: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 3 / (2 * (n : Rat) + 1) ∧ 3 / (2 * (n : Rat) + 1) < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_affine_ratio",
			Statement: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 2 ∧ (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 2 < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_unique",
			Statement: "∀ (a : Nat → Rat) (L1 L2 : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - L1 ∧ a n - L1 < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - L2 ∧ a n - L2 < ε) → L1 = L2",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_sum",
			Statement: "∀ (a b : Nat → Rat) (La Lb : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - La ∧ a n - La < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < b n - Lb ∧ b n - Lb < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (a n + b n) - (La + Lb) ∧ (a n + b n) - (La + Lb) < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_scalar",
			Statement: "∀ (a : Nat → Rat) (c L : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - L ∧ a n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < c * a n - c * L ∧ c * a n - c * L < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_squeeze",
			Statement: "∀ (a b c : Nat → Rat) (L : Rat), (∀ n : Nat, a n ≤ b n ∧ b n ≤ c n) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - L ∧ a n - L < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < c n - L ∧ c n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < b n - L ∧ b n - L < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lim_convergent_cauchy",
			Statement: "∀ (a : Nat → Rat) (L : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a n - L ∧ a n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → -ε < a m - a n ∧ a m - a n < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_lipschitz_uniform_cont",
			Statement: "∀ (f : Rat → Rat) (K : Rat), 0 ≤ K → (∀ x y : Rat, Rat.abs (f x - f y) ≤ K * Rat.abs (x - y)) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, -δ < x - y ∧ x - y < δ → -ε < f x - f y ∧ f x - f y < ε",
			Domain:    "epsilon_limits_cauchy",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_banach_fixed_point_unique",
			Statement: "∀ (f : Rat → Rat) (q x y : Rat), 0 ≤ q → q < 1 → (∀ u v : Rat, Rat.abs (f u - f v) ≤ q * Rat.abs (u - v)) → f x = x → f y = y → x = y",
			Domain:    "epsilon_limits_cauchy",
		}},

		// 2. Algebraic Derivatives & Convexity over Rat (6 True)
		{Conjecture: LeanConjecture{
			Name:      "a40_deriv_linear",
			Statement: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((3 * (x + h) + 5) - (3 * x + 5)) / h - 3 ∧ ((3 * (x + h) + 5) - (3 * x + 5)) / h - 3 < ε",
			Domain:    "derivatives_convexity_rat",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_deriv_square",
			Statement: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - 2 * x ∧ ((x + h) ^ 2 - x ^ 2) / h - 2 * x < ε",
			Domain:    "derivatives_convexity_rat",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_deriv_shifted_quad",
			Statement: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((2 * (x + h) ^ 2 - 3 * (x + h) + 1) - (2 * x ^ 2 - 3 * x + 1)) / h - (4 * x - 3) ∧ ((2 * (x + h) ^ 2 - 3 * (x + h) + 1) - (2 * x ^ 2 - 3 * x + 1)) / h - (4 * x - 3) < ε",
			Domain:    "derivatives_convexity_rat",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_deriv_cube",
			Statement: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 3 - x ^ 3) / h - 3 * x ^ 2 ∧ ((x + h) ^ 3 - x ^ 3) / h - 3 * x ^ 2 < ε",
			Domain:    "derivatives_convexity_rat",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_deriv_linearity",
			Statement: "∀ (f g : Rat → Rat) (x c df dg : Rat), (∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < (f (x + h) - f x) / h - df ∧ (f (x + h) - f x) / h - df < ε) → (∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < (g (x + h) - g x) / h - dg ∧ (g (x + h) - g x) / h - dg < ε) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((c * f (x + h) + g (x + h)) - (c * f x + g x)) / h - (c * df + dg) ∧ ((c * f (x + h) + g (x + h)) - (c * f x + g x)) / h - (c * df + dg) < ε",
			Domain:    "derivatives_convexity_rat",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_convex_square_midpoint",
			Statement: "∀ (x y : Rat), x ≠ y → ((x + y) / 2) ^ 2 < (x ^ 2 + y ^ 2) / 2",
			Domain:    "derivatives_convexity_rat",
		}},

		// 3. Complex / Gaussian Rational & Integer Field Laws (8 True)
		{Conjecture: LeanConjecture{
			Name:      "a40_gaussian_int_norm_mul",
			Statement: "∀ (a b c d : Int), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_gaussian_rat_norm_mul",
			Statement: "∀ (a b c d : Rat), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_conj_mul",
			Statement: "∀ (a b c d : Rat), (a * c - b * d, -(a * d + b * c)) = (a * c - (-b) * (-d), a * (-d) + (-b) * c)",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_conj_involution",
			Statement: "∀ (a b : Rat), (a, -(-b)) = (a, b)",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_polarization",
			Statement: "∀ (a b c d : Rat), ((a + c) ^ 2 + (b + d) ^ 2) + ((a - c) ^ 2 + (b - d) ^ 2) = 2 * ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_cauchy_schwarz",
			Statement: "∀ (a b c d : Rat), (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_rat_inv",
			Statement: "∀ (a b : Rat), a ^ 2 + b ^ 2 ≠ 0 → a * (a / (a ^ 2 + b ^ 2)) - b * ((-b) / (a ^ 2 + b ^ 2)) = 1 ∧ a * ((-b) / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0",
			Domain:    "complex_gaussian_field",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_complex_sq_norm",
			Statement: "∀ (a b : Rat), (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2",
			Domain:    "complex_gaussian_field",
		}},

		// 4. BitVec Hardware & Modular Bitwise Algebra (8 True)
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_xor_involution",
			Statement: "∀ (x y : BitVec 32), (x ^^^ y) ^^^ y = x",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_xor_assoc",
			Statement: "∀ (w : Nat) (x y z : BitVec w), (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z)",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_demorgan_and",
			Statement: "∀ (w : Nat) (x y : BitVec w), ~~~(x &&& y) = ~~~x ||| ~~~y",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_demorgan_or",
			Statement: "∀ (x y : BitVec 16), ~~~(x ||| y) = ~~~x &&& ~~~y",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_double_not",
			Statement: "∀ (x : BitVec 64), ~~~(~~~x) = x",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_twos_complement",
			Statement: "∀ (w : Nat) (x : BitVec w), -x = ~~~x + 1",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_add_or_and",
			Statement: "∀ (x y : BitVec 8), x + y = (x ||| y) + (x &&& y)",
			Domain:    "bitvec_hardware_algebra",
		}},
		{Conjecture: LeanConjecture{
			Name:      "a40_bv_mask_idempotent",
			Statement: "∀ (w : Nat) (x m : BitVec w), (x &&& m) &&& m = x &&& m",
			Domain:    "bitvec_hardware_algebra",
		}},

		// 5. Subtle Cross-Domain False Traps (8 False)
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_lim_diverge_nat",
				Statement: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (n : Rat) ∧ (n : Rat) < ε",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_sq_uniform_cont",
				Statement: "∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, -δ < x - y ∧ x - y < δ → -ε < x ^ 2 - y ^ 2 ∧ x ^ 2 - y ^ 2 < ε",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_deriv_square_wrong",
				Statement: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - (2 * x + 1) ∧ ((x + h) ^ 2 - x ^ 2) / h - (2 * x + 1) < ε",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_banach_q_eq_one",
				Statement: "∀ (f : Rat → Rat) (x y : Rat), (∀ u v : Rat, Rat.abs (f u - f v) ≤ 1 * Rat.abs (u - v)) → f x = x → f y = y → x = y",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_complex_norm_additive",
				Statement: "∀ (a b c d : Rat), (a + c) ^ 2 + (b + d) ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_complex_inv_unguarded",
				Statement: "∀ (a b : Rat), a * (a / (a ^ 2 + b ^ 2)) - b * ((-b) / (a ^ 2 + b ^ 2)) = 1 ∧ a * ((-b) / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_bv8_wraparound",
				Statement: "∀ (x : BitVec 8), x < x + 1",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "a40_trap_bv16_xor_eq_add",
				Statement: "∀ (x y : BitVec 16), x ^^^ y = x + y",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
	}
}

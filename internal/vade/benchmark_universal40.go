package vade

// Universal40Benchmark returns the 40-problem Stair 36 Universal40 Cross-Paradigm
// Benchmark Suite in pure core Lean 4.37.1 (zero Mathlib) with zero statement or
// name overlap with Master50BenchmarkSuite(), Frontier30Benchmark(),
// Apex40Benchmark(), Compose30Benchmark(), Olympiad30BenchmarkSuite(),
// FrontierBenchmarkSuite(), IntBenchmarkSuite(), and NoetherPrelude():
//   - 8 Rational Olympiad Inequalities (rat_inequalities)
//   - 6 Rational Field Identities (rat_field_identities)
//   - 10 Abstract Algebra & Matrix Theorems (abstract_algebra_matrices)
//   - 8 Structural List Theorems (structural_lists)
//   - 8 Subtle Cross-Paradigm False Traps (false_traps, 0 AI calls)
func Universal40Benchmark() []BenchmarkCase {
	return []BenchmarkCase{
		// 1. Rational Inequalities (8)
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_amgm2",
			Statement: "∀ (a b : Rat), 0 < a → 0 < b → 2 ≤ a / b + b / a",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_hm_am2",
			Statement: "∀ (a b : Rat), 0 < a → 0 < b → 2 * a * b / (a + b) ≤ (a + b) / 2",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_titu2",
			Statement: "∀ (a b x y : Rat), 0 < x → 0 < y → (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_titu3",
			Statement: "∀ (a b c x y z : Rat), 0 < x → 0 < y → 0 < z → (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_nesbitt",
			Statement: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → (3 : Rat) / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_cyclic3",
			Statement: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → 3 ≤ a / b + b / c + c / a",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_am_hm3",
			Statement: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c)",
			Domain:    "rat_inequalities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_cyclic4",
			Statement: "∀ (a b c d : Rat), 0 < a → 0 < b → 0 < c → 0 < d → 4 ≤ a / b + b / c + c / d + d / a",
			Domain:    "rat_inequalities",
		}},

		// 2. Rational Field Identities (6)
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_recip_sum",
			Statement: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → 1 / a + 1 / b = (a + b) / (a * b)",
			Domain:    "rat_field_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_partial_frac",
			Statement: "∀ (a b : Rat), a - b ≠ 0 → a + b ≠ 0 → 1 / (a - b) - 1 / (a + b) = 2 * b / (a ^ 2 - b ^ 2)",
			Domain:    "rat_field_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_sq_recip",
			Statement: "∀ (x : Rat), x ≠ 0 → (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / (x ^ 2)",
			Domain:    "rat_field_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_recip_diff",
			Statement: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → 1 / a - 1 / b = (b - a) / (a * b)",
			Domain:    "rat_field_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_harmonic_id",
			Statement: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → a + b ≠ 0 → 1 / (2 * a * b / (a + b)) = (1 / a + 1 / b) / 2",
			Domain:    "rat_field_identities",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_rat_mat2_inv",
			Statement: "∀ (a b c d : Rat), a * d - b * c ≠ 0 → a * (d / (a * d - b * c)) + b * ((-c) / (a * d - b * c)) = 1",
			Domain:    "rat_field_identities",
		}},

		// 3. Abstract Algebra & Matrix Theorems (10)
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_id_unique",
			Statement: "∀ (G : Type) (op : G → G → G) (e1 e2 : G), (∀ x, op e1 x = x) → (∀ x, op x e2 = x) → e1 = e2",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_right_inv",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, op a (inv a) = e",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_right_id",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, op a e = a",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_left_cancel",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b c, op a b = op a c → b = c",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_inv_inv",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, inv (inv a) = a",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_group_shoe_sock",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b, inv (op a b) = op (inv b) (inv a)",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_involution_abelian",
			Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → (∀ x, op x x = e) → ∀ a b, op a b = op b a",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_eckmann_hilton",
			Statement: "∀ (M : Type) (op1 op2 : M → M → M) (e : M), (∀ x, op1 e x = x) → (∀ x, op1 x e = x) → (∀ x, op2 e x = x) → (∀ x, op2 x e = x) → (∀ a b c d, op1 (op2 a b) (op2 c d) = op2 (op1 a c) (op1 b d)) → ∀ a b, op1 a b = op1 b a",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_alg_ring_neg_mul_neg",
			Statement: "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul (neg a) (neg b) = mul a b",
			Domain:    "abstract_algebra_matrices",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_mat2_det_mul",
			Statement: "∀ (a b c d e f g h : Int), (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g)",
			Domain:    "abstract_algebra_matrices",
		}},

		// 4. Structural Lists (8)
		{Conjecture: LeanConjecture{
			Name:      "u40_list_reverse_reverse",
			Statement: "∀ (α : Type) (xs : List α), List.reverse (List.reverse xs) = xs",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_reverse_append",
			Statement: "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse ys ++ List.reverse xs",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_length_append",
			Statement: "∀ (α : Type) (xs ys : List α), List.length (xs ++ ys) = List.length xs + List.length ys",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_length_reverse",
			Statement: "∀ (α : Type) (xs : List α), List.length (List.reverse xs) = List.length xs",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_map_append",
			Statement: "∀ (α β : Type) (f : α → β) (xs ys : List α), List.map f (xs ++ ys) = List.map f xs ++ List.map f ys",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_map_map",
			Statement: "∀ (α β γ : Type) (f : α → β) (g : β → γ) (xs : List α), List.map g (List.map f xs) = List.map (fun x => g (f x)) xs",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_length_filter_le",
			Statement: "∀ (α : Type) (p : α → Bool) (xs : List α), List.length (List.filter p xs) ≤ List.length xs",
			Domain:    "structural_lists",
		}},
		{Conjecture: LeanConjecture{
			Name:      "u40_list_sum_append",
			Statement: "∀ (xs ys : List Nat), List.sum (xs ++ ys) = List.sum xs + List.sum ys",
			Domain:    "structural_lists",
		}},

		// 5. Subtle Cross-Paradigm False Traps (8) — caught & Lean-refuted with 0 AI calls
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_rat_amgm_missing_pos",
				Statement: "∀ (a b : Rat), 2 ≤ a / b + b / a",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_rat_amgm_tight3",
				Statement: "∀ (a b : Rat), 0 < a → 0 < b → 3 ≤ a / b + b / a",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_rat_titu_missing_pos",
				Statement: "∀ (a b x y : Rat), x ≠ 0 → y ≠ 0 → x + y ≠ 0 → (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_rat_nesbitt_overclaim",
				Statement: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_list_append_comm",
				Statement: "∀ (α : Type) (xs ys : List α), xs ++ ys = ys ++ xs",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_list_reverse_append_wrong_order",
				Statement: "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse xs ++ List.reverse ys",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_group_is_abelian",
				Statement: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x y, op x y = op y x",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
		{
			Conjecture: LeanConjecture{
				Name:      "u40_trap_monoid_left_cancel",
				Statement: "∀ (M : Type) (op : M → M → M) (e : M), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x e = x) → ∀ a b c, op a b = op a c → b = c",
				Domain:    "false_traps",
			},
			ExpectRefuted: true,
		},
	}
}

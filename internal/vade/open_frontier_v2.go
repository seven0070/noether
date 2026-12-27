package vade

import (
	"fmt"
	"strings"
)

// of2ExtraOpenProblems returns the Stair 42 genuine unsolved open problems
// (Erdos-Straus, Beal's Conjecture, Landau's 4th / Bunyakovsky n^2 + 1)
// formalized in pure core Lean 4.37.1 with zero Mathlib and zero sorry.
func of2ExtraOpenProblems() []OpenProblem {
	return []OpenProblem{
		{
			ID:          "erdos_straus",
			Name:        "open_erdos_straus_4_over_n",
			Title:       "Erdos-Straus Conjecture (4/n = 1/x + 1/y + 1/z)",
			Domain:      "number_theory_egyptian_fractions",
			Statement:   "∀ n : Nat, 2 ≤ n → ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1948 (Paul Erdos and Ernst G. Straus). Parametric congruence identities cover 59/60 (98.33%) of all positive integers modulo 120, leaving residue classes 1 and 49 (mod 120) without a uniform finite covering.",
		},
		{
			ID:          "beal",
			Name:        "open_beal_conjecture",
			Title:       "Beal's Conjecture",
			Domain:      "number_theory_diophantine",
			Statement:   "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1993 (Andrew Beal; $1,000,000 prize problem). Generalizes Fermat's Last Theorem: any positive integer solution to a^x + b^y = c^z with x, y, z >= 3 must share a common prime factor.",
		},
		{
			ID:          "bunyakovsky_sq1",
			Name:        "open_landau_n_sq_plus_1_primes",
			Title:       "Landau's 4th Problem (Bunyakovsky for n^2 + 1)",
			Domain:      "number_theory_primes",
			Statement:   ofIsPrimePrefix + "∀ N : Nat, ∃ n : Nat, N ≤ n ∧ isPrime (n * n + 1)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1857 (Viktor Bunyakovsky) and 1912 (Edmund Landau's 4th problem). Iwaniec (1978) proved infinitely many n^2 + 1 have at most two prime factors, but infinitely many primes remains unsolved.",
		},
	}
}

// -----------------------------------------------------------------------------
// Erdos-Straus Conjecture: Congruence-Class Parametric Proofs & False Probes
// -----------------------------------------------------------------------------

func of2ErdosStrausWitnessProof(requireKGe1 bool, xExpr, yExpr, zExpr string) string {
	introLine := "intro k"
	if requireKGe1 {
		introLine = "intro k hk"
	}
	return strings.Join([]string{
		introLine,
		fmt.Sprintf("refine ⟨%s, %s, %s, ?_, ?_, ?_, ?_⟩", xExpr, yExpr, zExpr),
		"· grind",
		"· grind",
		"· grind",
		"· grind",
	}, "\n")
}

func of2GenerateErdosStrausRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	// 1. Structural invariants (Round 1, skipped once learned).
	invariants := []FrontierSubGoal{
		{
			Name:        "erdos_straus_base_2",
			Kind:        "invariant",
			Round:       round,
			Statement:   "∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = 2 * (y * z + x * z + x * y)",
			ProofBody:   "exact ⟨1, 2, 2, by omega, by omega, by omega, by omega⟩",
			Description: "Base Erdos-Straus witness at n = 2: 4/2 = 1/1 + 1/2 + 1/2",
		},
		{
			Name:      "erdos_straus_scale_closure",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ m n x y z : Nat, 1 ≤ m → 1 ≤ x → 1 ≤ y → 1 ≤ z → 4 * x * y * z = n * (y * z + x * z + x * y) → ∃ x' y' z' : Nat, 1 ≤ x' ∧ 1 ≤ y' ∧ 1 ≤ z' ∧ 4 * x' * y' * z' = (m * n) * (y' * z' + x' * z' + x' * y')",
			ProofBody: strings.Join([]string{
				"intro m n x y z hm hx hy hz heq",
				"refine ⟨m * x, m * y, m * z, Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩",
				"grind",
			}, "\n"),
			Description: "Multiplicative closure: any Erdos-Straus decomposition for n scales to m * n for all m >= 1 (reducing the conjecture to primes)",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	// 2. Infinite congruence-class parametric proofs by round:
	//    Round 1: mod 2 = 0, mod 4 = 3, mod 3 = 2  => 10/12 (83.33%) of N
	//    Round 2: + mod 3 = 0, mod 24 = 13         => 23/24 (95.83%) of N
	//    Round 3: + mod 5 = 0, mod 120 = 73, 97    => 118/120 = 59/60 (98.33%) of N
	congruences := []FrontierSubGoal{
		{
			Name:        "erdos_straus_mod2_0",
			Kind:        "congruence_descent",
			Round:       1,
			Modulus:     2,
			Residue:     0,
			Steps:       1,
			Statement:   "∀ k : Nat, 1 ≤ k → ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (2 * k) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(true, "k", "2 * k", "2 * k"),
			Description: "Parametric Erdos-Straus identity for n = 2k (0 mod 2): 4/(2k) = 1/k + 1/(2k) + 1/(2k)",
		},
		{
			Name:        "erdos_straus_mod4_3",
			Kind:        "congruence_descent",
			Round:       1,
			Modulus:     4,
			Residue:     3,
			Steps:       1,
			Statement:   "∀ k : Nat, ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (4 * k + 3) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(false, "k + 1", "2 * (k + 1) * (4 * k + 3)", "2 * (k + 1) * (4 * k + 3)"),
			Description: "Parametric Erdos-Straus identity for n = 4k + 3 (3 mod 4): 4/(4k+3) = 1/(k+1) + 1/(2(k+1)(4k+3)) + 1/(2(k+1)(4k+3))",
		},
		{
			Name:        "erdos_straus_mod3_2",
			Kind:        "congruence_descent",
			Round:       1,
			Modulus:     3,
			Residue:     2,
			Steps:       1,
			Statement:   "∀ k : Nat, ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (3 * k + 2) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(false, "k + 1", "3 * k + 2", "(k + 1) * (3 * k + 2)"),
			Description: "Parametric Erdos-Straus identity for n = 3k + 2 (2 mod 3): 4/(3k+2) = 1/(k+1) + 1/(3k+2) + 1/((k+1)(3k+2))",
		},
		{
			Name:        "erdos_straus_mod3_0",
			Kind:        "congruence_descent",
			Round:       2,
			Modulus:     3,
			Residue:     0,
			Steps:       2,
			Statement:   "∀ k : Nat, 1 ≤ k → ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (3 * k) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(true, "k", "6 * k", "6 * k"),
			Description: "Parametric Erdos-Straus identity for n = 3k (0 mod 3): 4/(3k) = 1/k + 1/(6k) + 1/(6k)",
		},
		{
			Name:        "erdos_straus_mod24_13",
			Kind:        "congruence_descent",
			Round:       2,
			Modulus:     24,
			Residue:     13,
			Steps:       2,
			Statement:   "∀ k : Nat, ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (24 * k + 13) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(false, "6 * k + 4", "2 * (3 * k + 2) * (24 * k + 13)", "(3 * k + 2) * (24 * k + 13)"),
			Description: "Parametric Erdos-Straus identity for n = 24k + 13 (13 mod 24): leaves only 1 mod 24 uncovered",
		},
		{
			Name:        "erdos_straus_mod5_0",
			Kind:        "congruence_descent",
			Round:       3,
			Modulus:     5,
			Residue:     0,
			Steps:       3,
			Statement:   "∀ k : Nat, 1 ≤ k → ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (5 * k) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(true, "2 * k", "4 * k", "20 * k"),
			Description: "Parametric Erdos-Straus identity for n = 5k (0 mod 5, covering 25 mod 120): 4/(5k) = 1/(2k) + 1/(4k) + 1/(20k)",
		},
		{
			Name:        "erdos_straus_mod120_73",
			Kind:        "congruence_descent",
			Round:       3,
			Modulus:     120,
			Residue:     73,
			Steps:       3,
			Statement:   "∀ k : Nat, ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (120 * k + 73) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(false, "10 * (3 * k + 2)", "2 * (3 * k + 2) * (120 * k + 73)", "5 * (3 * k + 2) * (120 * k + 73)"),
			Description: "Parametric Erdos-Straus identity for n = 120k + 73 (73 mod 120)",
		},
		{
			Name:        "erdos_straus_mod120_97",
			Kind:        "congruence_descent",
			Round:       3,
			Modulus:     120,
			Residue:     97,
			Steps:       3,
			Statement:   "∀ k : Nat, ∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = (120 * k + 97) * (y * z + x * z + x * y)",
			ProofBody:   of2ErdosStrausWitnessProof(false, "5 * (6 * k + 5)", "2 * (6 * k + 5) * (120 * k + 97)", "10 * (6 * k + 5) * (120 * k + 97)"),
			Description: "Parametric Erdos-Straus identity for n = 120k + 97 (97 mod 120): lifts total density to 59/60 (98.33%)",
		},
	}
	for _, cg := range congruences {
		if cg.Round <= round && !alreadyLearned[cg.Name] {
			cg.Round = round
			subGoals = append(subGoals, cg)
		}
	}

	// 3. False sub-conjecture probes for epistemic refutation learning.
	falseProbes := []FrontierSubGoal{
		{
			Name:      "erdos_straus_false_two_unit_fractions",
			Kind:      "false_probe",
			Round:     1,
			Statement: "∀ n : Nat, 2 ≤ n → ∃ x y : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 4 * x * y = n * (x + y)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h 5 (by omega) with ⟨x, y, hx, hy, heq⟩",
				"by_cases hx3 : x < 3",
				"· have hxc : x = 1 ∨ x = 2 := by omega",
				"  rcases hxc with rfl | rfl <;> omega",
				"· by_cases hy3 : y < 3",
				"  · have hyc : y = 1 ∨ y = 2 := by omega",
				"    rcases hyc with rfl | rfl <;> omega",
				"  · have h1 : 3 * y ≤ x * y := Nat.mul_le_mul_right y (by omega)",
				"    have h2 : 3 * x ≤ x * y := by",
				"      have := Nat.mul_le_mul_left x (show 3 ≤ y by omega)",
				"      rw [Nat.mul_comm] at this",
				"      exact this",
				"    have h4 : 4 * x * y = 4 * (x * y) := Nat.mul_assoc 4 x y",
				"    omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: 4/n is always a sum of two unit fractions (refuted at n = 5)",
		},
		{
			Name:      "erdos_straus_false_equal_denominators",
			Kind:      "false_probe",
			Round:     2,
			Statement: "∀ n : Nat, 2 ≤ n → ∃ x : Nat, 1 ≤ x ∧ 4 * x = 3 * n",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h 2 (by omega) with ⟨x, hx, heq⟩",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: 4/n = 3/x always has an integer solution (refuted at n = 2)",
		},
		{
			Name:      "erdos_straus_false_holds_for_n_eq_0",
			Kind:      "false_probe",
			Round:     3,
			Statement: "∃ x y z : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = 0 * (y * z + x * z + x * y)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h with ⟨x, y, z, hx, hy, hz, heq⟩",
				"have hpos : 0 < 4 * x * y * z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hx) hy) hz",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: Erdos-Straus equation holds for n = 0 with positive denominators (refuted by positivity)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	// 4. Genuine remaining obstructions by round.
	var obstructions []FrontierObstruction
	switch {
	case round == 1:
		obstructions = []FrontierObstruction{
			{
				Modulus:     12,
				Residue:     1,
				MaxSteps:    1,
				Description: "Residue 1 (mod 12) remains uncovered after Round 1 (10/12 covered)",
			},
			{
				Modulus:     12,
				Residue:     9,
				MaxSteps:    1,
				Description: "Residue 9 (mod 12) remains uncovered after Round 1 (10/12 covered)",
			},
		}
	case round == 2:
		obstructions = []FrontierObstruction{
			{
				Modulus:     24,
				Residue:     1,
				MaxSteps:    2,
				Description: "Residue 1 (mod 24) remains the sole uncovered residue class after Round 2 (23/24 covered)",
			},
		}
	default:
		obstructions = []FrontierObstruction{
			{
				Modulus:     120,
				Residue:     1,
				MaxSteps:    3,
				Description: "Residue 1 (mod 120) remains open after Round 3 parametric identities (118/120 = 59/60 covered)",
			},
			{
				Modulus:     120,
				Residue:     49,
				MaxSteps:    3,
				Description: "Residue 49 (mod 120) remains open after Round 3 parametric identities (118/120 = 59/60 covered)",
			},
		}
	}

	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Beal's Conjecture: Divisibility Invariants, Bounded Boxes & False Probes
// -----------------------------------------------------------------------------

func of2BuildBealCubesBoundedSubGoal(round int, maxBase uint64) FrontierSubGoal {
	name := fmt.Sprintf("beal_bounded_cubes_le_%d", maxBase)
	stmt := fmt.Sprintf(
		"∀ a b c : Nat, 1 ≤ a → a ≤ %d → 1 ≤ b → b ≤ %d → 1 ≤ c → c ≤ %d → a ^ 3 + b ^ 3 = c ^ 3 → 1 < Nat.gcd a (Nat.gcd b c)",
		maxBase, maxBase, maxBase,
	)
	bound := maxBase + 1
	pb := strings.Join([]string{
		"intro a b c ha1 ha2 hb1 hb2 hc1 hc2 heq",
		fmt.Sprintf("have hdec : ∀ x y z : Fin %d, 1 ≤ x.val → 1 ≤ y.val → 1 ≤ z.val → x.val ^ 3 + y.val ^ 3 = z.val ^ 3 → 1 < Nat.gcd x.val (Nat.gcd y.val z.val) := by decide", bound),
		"exact hdec ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ha1 hb1 hc1 heq",
	}, "\n")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified Beal/FLT cube check: no coprime solution to a^3 + b^3 = c^3 for 1 <= a, b, c <= %d", maxBase),
	}
}

func of2BuildBealExpBoxSubGoal(round int) FrontierSubGoal {
	stmt := "∀ a b c x y z : Nat, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → 1 ≤ c → c ≤ 5 → 3 ≤ x → x ≤ 4 → 3 ≤ y → y ≤ 4 → 3 ≤ z → z ≤ 4 → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)"
	pb := strings.Join([]string{
		"intro a b c x y z ha1 ha2 hb1 hb2 hc1 hc2 hx1 hx2 hy1 hy2 hz1 hz2 heq",
		"have hdec : ∀ da db dc : Fin 5, ∀ dx dy dz : Fin 2, (da.val + 1) ^ (dx.val + 3) + (db.val + 1) ^ (dy.val + 3) = (dc.val + 1) ^ (dz.val + 3) → 1 < Nat.gcd (da.val + 1) (Nat.gcd (db.val + 1) (dc.val + 1)) := by decide",
		"have h := hdec ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩ ⟨x - 3, by omega⟩ ⟨y - 3, by omega⟩ ⟨z - 3, by omega⟩",
		"have ha : a - 1 + 1 = a := by omega",
		"have hb : b - 1 + 1 = b := by omega",
		"have hc : c - 1 + 1 = c := by omega",
		"have hx : x - 3 + 3 = x := by omega",
		"have hy : y - 3 + 3 = y := by omega",
		"have hz : z - 3 + 3 = z := by omega",
		"simp only [ha, hb, hc, hx, hy, hz] at h",
		"exact h heq",
	}, "\n")
	return FrontierSubGoal{
		Name:        "beal_bounded_box_5_exp_3_4",
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: "Certified Beal multi-exponent box: every solution to a^x + b^y = c^z with a,b,c in [1,5] and x,y,z in [3,4] satisfies gcd(a,b,c) > 1",
	}
}

func of2GenerateBealRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "beal_common_factor_2_of_even_ab",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ x → 1 ≤ y → 1 ≤ z → a % 2 = 0 → b % 2 = 0 → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)",
			ProofBody: strings.Join([]string{
				"intro a b c x y z ha1 hb1 hc1 hx hy hz ha2 hb2 heq",
				"have hdvd_pow : ∀ u e : Nat, 1 ≤ e → u % 2 = 0 → (u ^ e) % 2 = 0 := by",
				"  intro u e he hu",
				"  cases e with",
				"  | zero => omega",
				"  | succ e' => rw [Nat.pow_succ, Nat.mul_mod, hu]; simp",
				"have hax : (a ^ x) % 2 = 0 := hdvd_pow a x hx ha2",
				"have hby : (b ^ y) % 2 = 0 := hdvd_pow b y hy hb2",
				"have hcz : (c ^ z) % 2 = 0 := by rw [← heq, Nat.add_mod, hax, hby]",
				"have hc2 : c % 2 = 0 := by",
				"  by_cases h : c % 2 = 0",
				"  · exact h",
				"  · exfalso",
				"    have hodd : ∀ e : Nat, (c ^ e) % 2 = 1 := by",
				"      intro e; induction e with",
				"      | zero => simp",
				"      | succ e' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]; omega",
				"    have := hodd z",
				"    omega",
				"have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2",
				"have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb2",
				"have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc2",
				"have h2g : 2 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h2a (Nat.dvd_gcd h2b h2c)",
				"have hpos : 0 < Nat.gcd a (Nat.gcd b c) := Nat.gcd_pos_of_pos_left _ (by omega)",
				"have hle : 2 ≤ Nat.gcd a (Nat.gcd b c) := Nat.le_of_dvd hpos h2g",
				"omega",
			}, "\n"),
			Description: "Universal parity invariant: if a and b are even and a^x + b^y = c^z (x,y,z >= 1), then 2 divides gcd(a, b, c)",
		},
		{
			Name:      "beal_common_factor_3_of_div3_ab",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ x → 1 ≤ y → 1 ≤ z → a % 3 = 0 → b % 3 = 0 → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)",
			ProofBody: strings.Join([]string{
				"intro a b c x y z ha1 hb1 hc1 hx hy hz ha3 hb3 heq",
				"have hdvd_pow : ∀ u e : Nat, 1 ≤ e → u % 3 = 0 → (u ^ e) % 3 = 0 := by",
				"  intro u e he hu",
				"  cases e with",
				"  | zero => omega",
				"  | succ e' => rw [Nat.pow_succ, Nat.mul_mod, hu]; simp",
				"have hax : (a ^ x) % 3 = 0 := hdvd_pow a x hx ha3",
				"have hby : (b ^ y) % 3 = 0 := hdvd_pow b y hy hb3",
				"have hcz : (c ^ z) % 3 = 0 := by rw [← heq, Nat.add_mod, hax, hby]",
				"have hc3 : c % 3 = 0 := by",
				"  by_cases h : c % 3 = 0",
				"  · exact h",
				"  · exfalso",
				"    have hnz : ∀ e : Nat, (c ^ e) % 3 ≠ 0 := by",
				"      intro e; induction e with",
				"      | zero => simp",
				"      | succ e' ih =>",
				"        rw [Nat.pow_succ, Nat.mul_mod]",
				"        have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega",
				"        have hi' : (c ^ e') % 3 = 1 ∨ (c ^ e') % 3 = 2 := by omega",
				"        rcases hc' with hc' | hc' <;> rcases hi' with hi' | hi' <;> rw [hc', hi'] <;> decide",
				"    exact hnz z hcz",
				"have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero ha3",
				"have h3b : 3 ∣ b := Nat.dvd_of_mod_eq_zero hb3",
				"have h3c : 3 ∣ c := Nat.dvd_of_mod_eq_zero hc3",
				"have h3g : 3 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h3a (Nat.dvd_gcd h3b h3c)",
				"have hpos : 0 < Nat.gcd a (Nat.gcd b c) := Nat.gcd_pos_of_pos_left _ (by omega)",
				"have hle : 3 ≤ Nat.gcd a (Nat.gcd b c) := Nat.le_of_dvd hpos h3g",
				"omega",
			}, "\n"),
			Description: "Universal mod-3 invariant: if 3 divides a and b and a^x + b^y = c^z (x,y,z >= 1), then 3 divides gcd(a, b, c)",
		},
		{
			Name:        "beal_witness_2_3_plus_2_3_eq_2_4",
			Kind:        "invariant",
			Round:       round,
			Statement:   "2 ^ 3 + 2 ^ 3 = 2 ^ 4 ∧ 1 < Nat.gcd 2 (Nat.gcd 2 2)",
			ProofBody:   "decide",
			Description: "Canonical Beal witness: 2^3 + 2^3 = 2^4 with gcd(2, 2, 2) = 2 > 1",
		},
		{
			Name:        "beal_witness_3_3_plus_6_3_eq_3_5",
			Kind:        "invariant",
			Round:       round,
			Statement:   "3 ^ 3 + 6 ^ 3 = 3 ^ 5 ∧ 1 < Nat.gcd 3 (Nat.gcd 6 3)",
			ProofBody:   "decide",
			Description: "Canonical Beal witness: 3^3 + 6^3 = 3^5 with gcd(3, 6, 3) = 3 > 1",
		},
		{
			Name:        "beal_witness_7_3_plus_7_4_eq_14_3",
			Kind:        "invariant",
			Round:       round,
			Statement:   "7 ^ 3 + 7 ^ 4 = 14 ^ 3 ∧ 1 < Nat.gcd 7 (Nat.gcd 7 14)",
			ProofBody:   "decide",
			Description: "Canonical Beal witness: 7^3 + 7^4 = 14^3 with gcd(7, 7, 14) = 7 > 1",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	// Expanding bounded checks across rounds.
	maxCertifiedBase := uint64(4)
	for r := 1; r <= round; r++ {
		var sg FrontierSubGoal
		switch r {
		case 1:
			maxCertifiedBase = 4
			sg = of2BuildBealCubesBoundedSubGoal(round, 4)
		case 2:
			maxCertifiedBase = 6
			sg = of2BuildBealCubesBoundedSubGoal(round, 6)
		case 3:
			maxCertifiedBase = 6
			sg = of2BuildBealExpBoxSubGoal(round)
		default:
			maxCertifiedBase = uint64(6 + 2*(r-3))
			sg = of2BuildBealCubesBoundedSubGoal(round, maxCertifiedBase)
		}
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "beal_false_exponent_2_allowed",
			Kind:      "false_probe",
			Round:     1,
			Statement: "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 2 ≤ x → 2 ≤ y → 2 ≤ z → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h345 := h 3 4 5 2 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)",
				"have hgcd : Nat.gcd 3 (Nat.gcd 4 5) = 1 := by decide",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: Beal holds for exponents >= 2 (refuted by coprime Pythagorean triple 3^2 + 4^2 = 5^2)",
		},
		{
			Name:      "beal_false_z_eq_2_allowed",
			Kind:      "false_probe",
			Round:     2,
			Statement: "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 3 ≤ x → 3 ≤ y → 2 ≤ z → a ^ x + b ^ y = c ^ z → 1 < Nat.gcd a (Nat.gcd b c)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h123 := h 1 2 3 3 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)",
				"have hgcd : Nat.gcd 1 (Nat.gcd 2 3) = 1 := by decide",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: Beal holds when z >= 2 with x, y >= 3 (refuted by coprime 1^3 + 2^3 = 3^2)",
		},
		{
			Name:      "beal_false_no_solutions_at_all",
			Kind:      "false_probe",
			Round:     3,
			Statement: "∀ a b c x y z : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y ≠ c ^ z",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"exact h 2 2 2 3 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: a^x + b^y = c^z has no positive solutions at all for x, y, z >= 3 (refuted by 2^3 + 2^3 = 2^4)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	obstructions := []FrontierObstruction{
		{
			Modulus:     1,
			Residue:     0,
			MaxSteps:    int(maxCertifiedBase),
			Description: fmt.Sprintf("Unbounded coprime triples (a, b, c) with exponents x, y, z >= 3 remain open (finite boxes certified up to base %d)", maxCertifiedBase),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Landau's 4th Problem / Bunyakovsky for n^2 + 1
// -----------------------------------------------------------------------------

func of2NextLandauSq1AtLeast(start uint64) uint64 {
	n := start
	if n < 1 {
		n = 1
	}
	for {
		if ofIsPrimeNat(n*n + 1) {
			return n
		}
		n++
	}
}

func of2BuildLandauSq1BoundedSubGoal(round int, n uint64) FrontierSubGoal {
	p := n*n + 1
	name := fmt.Sprintf("landau_sq1_bounded_le_%d", n)
	stmt := fmt.Sprintf("%s∀ N : Nat, N ≤ %d → ∃ m : Nat, N ≤ m ∧ isPrime (m * m + 1)", ofIsPrimePrefix, n)
	pb := strings.Join([]string{
		"dsimp only",
		"intro N hN",
		fmt.Sprintf("refine ⟨%d, hN, ?_⟩", n),
		ofPrimeProofLines(p, ""),
	}, "\n")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified Landau n^2 + 1 prime witness at n = %d (%d^2 + 1 = %d is prime), covering all N <= %d", n, n, p, n),
	}
}

func of2GenerateBunyakovskySq1Round(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "landau_sq1_base_n1_n2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "isPrime (1 * 1 + 1) ∧ isPrime (2 * 2 + 1)",
			ProofBody: "dsimp only\nrefine ⟨?_, ?_⟩\n· " +
				strings.TrimPrefix(ofPrimeProofLines(2, "  "), "  ") + "\n· " +
				strings.TrimPrefix(ofPrimeProofLines(5, "  "), "  "),
			Description: "Base Landau n^2 + 1 prime witnesses: 1^2 + 1 = 2 and 2^2 + 1 = 5 are prime",
		},
		{
			Name:      "landau_sq1_even_for_ge2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 2 ≤ n → isPrime (n * n + 1) → n % 2 = 0",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro n hn hp",
				"by_cases h : n % 2 = 0",
				"· exact h",
				"· exfalso",
				"  have hsq : 4 ≤ n * n := Nat.mul_le_mul hn hn",
				"  have hn1 : n % 2 = 1 := by omega",
				"  have hmod : (n * n + 1) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hn1]",
				"  exact hp.2 2 (by omega) (by omega) hmod",
			}, "\n"),
			Description: "For n >= 2, if n^2 + 1 is prime then n must be even",
		},
		{
			Name:      "landau_sq1_last_digit",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 3 ≤ n → isPrime (n * n + 1) → n % 10 = 0 ∨ n % 10 = 4 ∨ n % 10 = 6",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro n hn hp",
				"have heven : n % 2 = 0 := by",
				"  by_cases h : n % 2 = 0",
				"  · exact h",
				"  · exfalso",
				"    have hsq : 9 ≤ n * n := Nat.mul_le_mul hn hn",
				"    have hn1 : n % 2 = 1 := by omega",
				"    have hmod : (n * n + 1) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hn1]",
				"    exact hp.2 2 (by omega) (by omega) hmod",
				"have h2 : (n % 10) % 2 = 0 := by rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 10)]; exact heven",
				"have hcases : n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8 := by omega",
				"rcases hcases with h0 | h2d | h4 | h6 | h8",
				"· exact Or.inl h0",
				"· exfalso",
				"  have hge8 : 8 ≤ n := by omega",
				"  have hsq : 64 ≤ n * n := Nat.mul_le_mul hge8 hge8",
				"  have h5 : n % 5 = 2 := by rw [← Nat.mod_mod_of_dvd n (by decide : 5 ∣ 10), h2d]",
				"  have hmod5 : (n * n + 1) % 5 = 0 := by rw [Nat.add_mod, Nat.mul_mod, h5]",
				"  exact hp.2 5 (by omega) (by omega) hmod5",
				"· exact Or.inr (Or.inl h4)",
				"· exact Or.inr (Or.inr h6)",
				"· exfalso",
				"  have hge8 : 8 ≤ n := by omega",
				"  have hsq : 64 ≤ n * n := Nat.mul_le_mul hge8 hge8",
				"  have h5 : n % 5 = 3 := by rw [← Nat.mod_mod_of_dvd n (by decide : 5 ∣ 10), h8]",
				"  have hmod5 : (n * n + 1) % 5 = 0 := by rw [Nat.add_mod, Nat.mul_mod, h5]",
				"  exact hp.2 5 (by omega) (by omega) hmod5",
			}, "\n"),
			Description: "For n >= 3, if n^2 + 1 is prime then n ends in 0, 4, or 6 in base 10",
		},
		{
			Name:      "landau_sq1_not_div3",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, (n * n + 1) % 3 ≠ 0",
			ProofBody: strings.Join([]string{
				"intro n",
				"rw [Nat.add_mod, Nat.mul_mod]",
				"have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega",
				"rcases h with h | h | h <;> rw [h] <;> decide",
			}, "\n"),
			Description: "Universal mod-3 non-divisibility: n^2 + 1 is never divisible by 3 (-1 is a quadratic non-residue mod 3)",
		},
		{
			Name:      "landau_sq1_not_div7",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, (n * n + 1) % 7 ≠ 0",
			ProofBody: strings.Join([]string{
				"intro n",
				"rw [Nat.add_mod, Nat.mul_mod]",
				"have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega",
				"rcases h with h | h | h | h | h | h | h <;> rw [h] <;> decide",
			}, "\n"),
			Description: "Universal mod-7 non-divisibility: n^2 + 1 is never divisible by 7 (-1 is a quadratic non-residue mod 7)",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	var maxCertifiedN uint64
	for r := 1; r <= round; r++ {
		target := uint64(20 * r)
		if target <= maxCertifiedN {
			target = maxCertifiedN + 1
		}
		n := of2NextLandauSq1AtLeast(target)
		maxCertifiedN = n
		sg := of2BuildLandauSq1BoundedSubGoal(round, n)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "landau_sq1_false_all_even_prime",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ k : Nat, 1 ≤ k → isPrime ((2 * k) * (2 * k) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h4 := h 4 (by omega)",
				"exact h4.2 5 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: (2k)^2 + 1 is prime for all k >= 1 (refuted at k = 4, 65 = 5 * 13)",
		},
		{
			Name:      "landau_sq1_false_all_mul10_prime",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ k : Nat, 1 ≤ k → isPrime ((10 * k) * (10 * k) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h3 := h 3 (by omega)",
				"exact h3.2 17 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: (10k)^2 + 1 is prime for all k >= 1 (refuted at k = 3, 901 = 17 * 53)",
		},
		{
			Name:      "landau_sq1_false_no_prime_ge_100",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 10 ≤ n → ¬ isPrime (n * n + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"apply h 10 (by omega)",
				ofPrimeProofLines(101, ""),
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: no prime of the form n^2 + 1 exists for n >= 10 (refuted at n = 10, 101 is prime)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	obstructions := []FrontierObstruction{
		{
			Modulus:     10,
			Residue:     0,
			MaxSteps:    int(maxCertifiedN),
			Description: fmt.Sprintf("Unbounded thresholds N > %d remain open (largest certified n^2 + 1 prime witness at n = %d, p = %d)", maxCertifiedN, maxCertifiedN, maxCertifiedN*maxCertifiedN+1),
		},
	}
	return subGoals, obstructions
}

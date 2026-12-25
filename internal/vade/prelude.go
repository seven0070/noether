package vade

// NoetherPrelude returns Noether's custom zero-Mathlib, pure-Lean-4 foundational
// Nat lemma library (16 lemmas covering modular arithmetic, algebra, inequalities,
// and induction). Every entry is verified against Lean 4 with standard axioms only
// by TestNoetherPreludeAllVerifiedByLean.
func NoetherPrelude() []VerifiedLemma {
	return []VerifiedLemma{
		{
			Name:      "noether_even_mod2",
			Statement: "∀ n : Nat, (2 * n) % 2 = 0",
			Domain:    "number_theory",
			ProofBody: "omega",
		},
		{
			Name:      "noether_even_sq_mod4",
			Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0",
			Domain:    "number_theory",
			ProofBody: "intro n\nrw [Nat.mul_mul_mul_comm]\nomega",
		},
		{
			Name:      "noether_odd_sq_mod4",
			Statement: "∀ n : Nat, (2 * n + 1) * (2 * n + 1) % 4 = 1",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave h : (2 * n) * (2 * n) = 4 * (n * n) := by\n  rw [Nat.mul_mul_mul_comm]\nrw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h]\nomega",
		},
		{
			Name:      "noether_sum_even_sq_mod4",
			Statement: "∀ a b : Nat, ((2 * a) * (2 * a) + (2 * b) * (2 * b)) % 4 = 0",
			Domain:    "number_theory",
			ProofBody: "intro a b\nrw [Nat.add_mod, noether_even_sq_mod4 a, noether_even_sq_mod4 b]",
		},
		{
			Name:      "noether_even_cube_mod8",
			Statement: "∀ n : Nat, (2 * n) * (2 * n) * (2 * n) % 8 = 0",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave h : (2 * n) * (2 * n) * (2 * n) = 8 * (n * n * n) := by\n  have h1 : (2 * n) * (2 * n) * (2 * n) = 2 * (2 * (2 * (n * n * n))) := by\n    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]\n  omega\nrw [h]\nomega",
		},
		{
			Name:      "noether_sq_mod3_ne2",
			Statement: "∀ n : Nat, (n * n) % 3 ≠ 2",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\nrcases h with h | h | h <;> simp [Nat.mul_mod, h]",
		},
		{
			Name:      "noether_sq_mod4_le1",
			Statement: "∀ n : Nat, (n * n) % 4 ≤ 1",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega\nrcases h with h | h | h | h <;> simp [Nat.mul_mod, h]",
		},
		{
			Name:      "noether_consec_prod_mod2",
			Statement: "∀ n : Nat, (n * (n + 1)) % 2 = 0",
			Domain:    "number_theory",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by\n    rw [Nat.mul_comm (k + 1) (k + 1 + 1), Nat.add_assoc k 1 1, Nat.add_mul]\n  rw [h, Nat.add_mul_mod_self_left]\n  exact ih",
		},
		{
			Name:      "noether_consec3_mod6",
			Statement: "∀ n : Nat, (n * (n + 1) * (n + 2)) % 6 = 0",
			Domain:    "number_theory",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have h := noether_consec_prod_mod2 (k + 1)\n  have h1 : (k + 1) * (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 1 + 1) * k + (k + 1) * (k + 1 + 1) * 3 :=\n    Nat.mul_add ((k + 1) * (k + 1 + 1)) k 3\n  have h2 : (k + 1) * (k + 1 + 1) * k = k * (k + 1) * (k + 2) :=\n    (Nat.mul_comm ((k + 1) * (k + 1 + 1)) k).trans (Nat.mul_assoc k (k + 1) (k + 2)).symm\n  rw [h1, h2]\n  generalize k * (k + 1) * (k + 2) = a at ih ⊢\n  generalize (k + 1) * (k + 1 + 1) = b at h ⊢\n  omega",
		},
		{
			Name:      "noether_fermat_little_3",
			Statement: "∀ n : Nat, (n * n * n) % 3 = n % 3",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\nrcases h with h | h | h <;> simp [Nat.mul_mod, h]",
		},
		{
			Name:      "noether_binomial_distrib",
			Statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + a * b + (b * a + b * b)",
			Domain:    "algebra",
			ProofBody: "intro a b\nrw [Nat.add_mul, Nat.mul_add, Nat.mul_add]",
		},
		{
			Name:      "noether_add_sq_nat",
			Statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b",
			Domain:    "algebra",
			ProofBody: "intro a b\nrw [noether_binomial_distrib, Nat.two_mul, Nat.add_mul, Nat.mul_comm b a]\nomega",
		},
		{
			Name:      "noether_diff_sq_nat",
			Statement: "∀ a b : Nat, b ≤ a → (a - b) * (a + b) = a * a - b * b",
			Domain:    "algebra",
			ProofBody: "intro a b h\nobtain ⟨d, rfl⟩ := Nat.le.dest h\nrw [Nat.add_sub_cancel_left, noether_binomial_distrib]\nhave key : d * (b + d + b) = b * d + (d * b + d * d) := by\n  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b d]\n  omega\nrw [key]\nomega",
		},
		{
			Name:      "noether_am_gm2_nat",
			Statement: "∀ a b : Nat, 2 * a * b ≤ a * a + b * b",
			Domain:    "algebra",
			ProofBody: "intro a b\nrcases Nat.le_total a b with h | h\n· obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h\n  subst hk\n  have h1 := Nat.mul_comm k a\n  have h2 := Nat.zero_le (k * k)\n  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]\n  omega\n· obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h\n  subst hk\n  have h1 := Nat.mul_comm k b\n  have h2 := Nat.zero_le (k * k)\n  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]\n  omega",
		},
		{
			Name:      "noether_3var_quad_nat",
			Statement: "∀ a b c : Nat, a * b + b * c + c * a ≤ a * a + b * b + c * c",
			Domain:    "algebra",
			ProofBody: "intro a b c\nhave h1 := noether_am_gm2_nat a b\nhave h2 := noether_am_gm2_nat b c\nhave h3 := noether_am_gm2_nat c a\nrw [Nat.mul_assoc] at h1 h2 h3\nomega",
		},
		{
			Name:      "noether_bernoulli_nat",
			Statement: "∀ n x : Nat, 1 + n * x ≤ (1 + x) ^ n",
			Domain:    "induction",
			ProofBody: "intro n x\ninduction n with\n| zero => simp\n| succ k ih =>\n  have h1 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) := Nat.mul_le_mul_right (1 + x) ih\n  have h2 : (1 + k * x) * (1 + x) = 1 + (k + 1) * x + k * x * x := by\n    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]\n    omega\n  rw [Nat.pow_succ]\n  rw [h2] at h1\n  exact Nat.le_trans (Nat.le_add_right _ _) h1",
		},
		{
			Name:      "noether_pow2_gt_n",
			Statement: "∀ n : Nat, n < 2 ^ n",
			Domain:    "induction",
			ProofBody: "intro n\ninduction n with\n| zero => decide\n| succ k ih =>\n  have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k\n  rw [h]\n  omega",
		},
	}
}

// LoadPreludeInto adds all NoetherPrelude lemmas that are not already present
// into lib and returns the number of lemmas added.
func LoadPreludeInto(lib *LemmaLibrary) int {
	if lib == nil {
		return 0
	}
	added := 0
	for _, l := range NoetherPrelude() {
		if lib.Has(l.Name) {
			continue
		}
		if err := lib.Add(l); err == nil {
			added++
		}
	}
	return added
}

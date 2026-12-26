package vade

import "strings"

type coreLeanDef struct {
	Symbol string
	Header string
	Source string
}

var noetherCoreLeanDefs = []coreLeanDef{
	{
		Symbol: "NoetherPrime",
		Header: "def NoetherPrime ",
		Source: "def NoetherPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p\n",
	},
	{
		Symbol: "noetherFact",
		Header: "def noetherFact ",
		Source: "def noetherFact : Nat → Nat\n  | 0 => 1\n  | n + 1 => (n + 1) * noetherFact n\n",
	},
	{
		Symbol: "noetherSum",
		Header: "def noetherSum ",
		Source: "def noetherSum (f : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | n + 1 => noetherSum f n + f n\n",
	},
	{
		Symbol: "noetherFib",
		Header: "def noetherFib ",
		Source: "def noetherFib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => noetherFib (n + 1) + noetherFib n\n",
	},
	{
		Symbol: "noetherChoose",
		Header: "def noetherChoose ",
		Source: "def noetherChoose : Nat → Nat → Nat\n  | _, 0 => 1\n  | 0, _ + 1 => 0\n  | n + 1, k + 1 => noetherChoose n k + noetherChoose n (k + 1)\n",
	},
	{
		Symbol: "noetherDeg",
		Header: "def noetherDeg ",
		Source: "def noetherDeg (adj : Nat → Nat → Bool) (n u : Nat) : Nat :=\n  noetherSum (fun v => if adj u v then 1 else 0) n\n",
	},
	{
		Symbol: "noetherDegSum",
		Header: "def noetherDegSum ",
		Source: "def noetherDegSum (adj : Nat → Nat → Bool) (n : Nat) : Nat :=\n  noetherSum (fun u => noetherDeg adj n u) n\n",
	},
}

// EnsureCoreDefs prepends any pure core Noether Lean 4 definitions
// (NoetherPrime, noetherFact, noetherSum, noetherFib, noetherChoose,
// noetherDeg, noetherDegSum) referenced in src that are not already defined
// in src. It is idempotent, resolves transitive dependencies between core
// definitions, and adds zero overhead when none of those symbols are referenced.
func EnsureCoreDefs(src string) string {
	return EnsureCoreDefsFor(src, "")
}

// EnsureCoreDefsFor prepends any pure core Noether Lean 4 definitions referenced
// (directly or transitively) in either preamble or extraStmt that are not
// already defined in preamble.
func EnsureCoreDefsFor(preamble, extraStmt string) string {
	combined := preamble + "\n" + extraStmt
	needed := make([]bool, len(noetherCoreLeanDefs))
	changed := true
	for changed {
		changed = false
		for i, d := range noetherCoreLeanDefs {
			if needed[i] || strings.Contains(preamble, d.Header) {
				continue
			}
			if strings.Contains(combined, d.Symbol) {
				needed[i] = true
				combined += "\n" + d.Source
				changed = true
			}
		}
	}
	var prefix strings.Builder
	for i, d := range noetherCoreLeanDefs {
		if needed[i] {
			prefix.WriteString(d.Source)
			prefix.WriteByte('\n')
		}
	}
	if prefix.Len() == 0 {
		return preamble
	}
	return prefix.String() + preamble
}

// NoetherPrelude returns Noether's custom zero-Mathlib, pure-Lean-4 foundational
// lemma library (74 lemmas covering Nat modular arithmetic, algebra, induction,
// signed Int, divisibility/GCD, Prime numbers/Euclid's theorem/Euclid's Lemma/Irrationality,
// finite sums/Nicomachus, combinatorics, recurrences, finite pigeonhole, and finite graph theory).
// Every entry is verified against Lean 4 with standard axioms only by
// TestNoetherPreludeAllVerifiedByLean.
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
		// Signed Int foundational lemmas (Stair 14, zero Mathlib)
		{
			Name:      "noether_int_sq_nonneg",
			Statement: "∀ a : Int, 0 ≤ a * a",
			Domain:    "int",
			ProofBody: "intro a\nrcases Int.le_total 0 a with h | h\n· exact Int.mul_nonneg h h\n· have h' : 0 ≤ -a := by omega\n  have hmul := Int.mul_nonneg h' h'\n  have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]\n  omega",
		},
		{
			Name:      "noether_int_add_sq",
			Statement: "∀ a b : Int, (a + b) * (a + b) = a * a + 2 * a * b + b * b",
			Domain:    "int",
			ProofBody: "intro a b\nhave h1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by\n  rw [Int.add_mul, Int.mul_add, Int.mul_add]\nhave h2 : b * a = a * b := Int.mul_comm b a\nhave h3 : 2 * a * b = a * b + a * b := by\n  rw [Int.mul_assoc, Int.two_mul]\nomega",
		},
		{
			Name:      "noether_int_sub_sq",
			Statement: "∀ a b : Int, (a - b) * (a - b) = a * a - 2 * a * b + b * b",
			Domain:    "int",
			ProofBody: "intro a b\nhave h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by\n  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\nhave h2 : b * a = a * b := Int.mul_comm b a\nhave h3 : 2 * a * b = a * b + a * b := by\n  rw [Int.mul_assoc, Int.two_mul]\nomega",
		},
		{
			Name:      "noether_int_diff_sq",
			Statement: "∀ a b : Int, (a - b) * (a + b) = a * a - b * b",
			Domain:    "int",
			ProofBody: "intro a b\nhave h1 : (a - b) * (a + b) = a * a + a * b - (b * a + b * b) := by\n  rw [Int.sub_mul, Int.mul_add, Int.mul_add]\nhave h2 : b * a = a * b := Int.mul_comm b a\nomega",
		},
		{
			Name:      "noether_int_am_gm2",
			Statement: "∀ a b : Int, 2 * a * b ≤ a * a + b * b",
			Domain:    "int",
			ProofBody: "intro a b\nhave h1 := noether_int_sq_nonneg (a - b)\nhave h2 := noether_int_sub_sq a b\nomega",
		},
		{
			Name:      "noether_int_3var_quad",
			Statement: "∀ a b c : Int, a * b + b * c + c * a ≤ a * a + b * b + c * c",
			Domain:    "int",
			ProofBody: "intro a b c\nhave h1 := noether_int_am_gm2 a b\nhave h2 := noether_int_am_gm2 b c\nhave h3 := noether_int_am_gm2 c a\nhave m1 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b\nhave m2 : 2 * b * c = 2 * (b * c) := Int.mul_assoc 2 b c\nhave m3 : 2 * c * a = 2 * (c * a) := Int.mul_assoc 2 c a\nomega",
		},
		// Divisibility & GCD foundational lemmas (Stair 14, zero Mathlib)
		{
			Name:      "noether_dvd_add",
			Statement: "∀ d a b : Nat, d ∣ a → d ∣ b → d ∣ (a + b)",
			Domain:    "divisibility",
			ProofBody: "intro d a b ha hb\nexact Nat.dvd_add ha hb",
		},
		{
			Name:      "noether_dvd_mul_left",
			Statement: "∀ d a b : Nat, d ∣ b → d ∣ (a * b)",
			Domain:    "divisibility",
			ProofBody: "intro d a b h\nexact Nat.dvd_mul_left_of_dvd h a",
		},
		{
			Name:      "noether_dvd_trans",
			Statement: "∀ a b c : Nat, a ∣ b → b ∣ c → a ∣ c",
			Domain:    "divisibility",
			ProofBody: "intro a b c hab hbc\nexact Nat.dvd_trans hab hbc",
		},
		{
			Name:      "noether_gcd_dvd_add",
			Statement: "∀ a b : Nat, Nat.gcd a b ∣ (a + b)",
			Domain:    "divisibility",
			ProofBody: "intro a b\nexact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)",
		},
		// Prime Numbers, Factorials & Finite Sums (Stair 16, zero Mathlib)
		{
			Name:      "noether_prime_two",
			Statement: "NoetherPrime 2",
			Domain:    "primes",
			ProofBody: "refine ⟨by omega, ?_⟩\nintro d hd\nhave hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd\nhave hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)\nomega",
		},
		{
			Name:      "noether_prime_three",
			Statement: "NoetherPrime 3",
			Domain:    "primes",
			ProofBody: "refine ⟨by omega, ?_⟩\nintro d hd\nhave hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd\nhave hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)\nhave hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega\nrcases hcases with rfl | rfl | rfl\n· exact Or.inl rfl\n· rcases hd with ⟨k, hk⟩; omega\n· exact Or.inr rfl",
		},
		{
			Name:      "noether_fact_pos",
			Statement: "∀ n : Nat, 0 < noetherFact n",
			Domain:    "primes",
			ProofBody: "intro n\ninduction n with\n| zero => simp [noetherFact]\n| succ k ih =>\n  simp only [noetherFact]\n  exact Nat.mul_pos (Nat.succ_pos k) ih",
		},
		{
			Name:      "noether_dvd_fact",
			Statement: "∀ k n : Nat, 1 ≤ k → k ≤ n → k ∣ noetherFact n",
			Domain:    "primes",
			ProofBody: "intro k n hk hle\ninduction n with\n| zero => omega\n| succ m ih =>\n  simp only [noetherFact]\n  rcases Nat.eq_or_lt_of_le hle with rfl | hlt\n  · exact Nat.dvd_mul_right (m + 1) (noetherFact m)\n  · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) (m + 1)",
		},
		{
			Name:      "noether_exists_prime_dvd",
			Statement: "∀ n : Nat, 2 ≤ n → ∃ p : Nat, NoetherPrime p ∧ p ∣ n",
			Domain:    "primes",
			ProofBody: "intro n\ninduction n using Nat.strongRecOn with\n| ind n ih =>\n  intro hn\n  by_cases hp : NoetherPrime n\n  · exact ⟨n, hp, Nat.dvd_refl n⟩\n  · have hnot : ¬ (∀ d : Nat, d ∣ n → d = 1 ∨ d = n) := fun h => hp ⟨hn, h⟩\n    have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := Classical.byContradiction fun hnone => by\n      apply hnot\n      intro d hd\n      by_cases h1 : d = 1\n      · exact Or.inl h1\n      · by_cases h2 : d = n\n        · exact Or.inr h2\n        · exact False.elim (hnone ⟨d, hd, h1, h2⟩)\n    rcases hex with ⟨d, hdn, hd1, hdn_ne⟩\n    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)\n    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn\n    have hd_lt : d < n := by omega\n    have hd_ge2 : 2 ≤ d := by omega\n    rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩\n    exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩",
		},
		{
			Name:      "noether_euclid_inf_primes",
			Statement: "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p",
			Domain:    "primes",
			ProofBody: "intro n\nhave hpos : 0 < noetherFact n := noether_fact_pos n\nhave hge2 : 2 ≤ noetherFact n + 1 := by omega\nrcases noether_exists_prime_dvd (noetherFact n + 1) hge2 with ⟨p, hp, hpdvd⟩\nrefine ⟨p, ?_, hp⟩\nexact Classical.byContradiction fun hle => by\n  have hple : p ≤ n := by omega\n  have hpge1 : 1 ≤ p := by have := hp.1; omega\n  have hpfact : p ∣ noetherFact n := noether_dvd_fact p n hpge1 hple\n  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpfact).mp hpdvd\n  have hple1 : p ≤ 1 := Nat.le_of_dvd (by omega) hp1\n  have := hp.1\n  omega",
		},
		{
			Name:      "noether_sum_odds",
			Statement: "∀ n : Nat, noetherSum (fun k => 2 * k + 1) n = n * n",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherSum, ih]\n  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]\n  omega",
		},
		{
			Name:      "noether_gauss_sum",
			Statement: "∀ n : Nat, 2 * noetherSum (fun k => k) (n + 1) = n * (n + 1)",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have hstep : noetherSum (fun k => k) (k + 2) = noetherSum (fun k => k) (k + 1) + (k + 1) := rfl\n  rw [hstep, Nat.mul_add, ih]\n  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]\n  omega",
		},
		// Finite-Sum Linearity, Telescoping Factorial, Cauchy-Schwarz & Quartic (Stair 17, zero Mathlib)
		{
			Name:      "noether_sum_const",
			Statement: "∀ c n : Nat, noetherSum (fun _ => c) n = n * c",
			Domain:    "sums",
			ProofBody: "intro c n\ninduction n with\n| zero => simp [noetherSum]\n| succ k ih =>\n  simp only [noetherSum, ih]\n  rw [Nat.add_mul, Nat.one_mul]",
		},
		{
			Name:      "noether_sum_add",
			Statement: "∀ (f g : Nat → Nat) (n : Nat), noetherSum (fun k => f k + g k) n = noetherSum f n + noetherSum g n",
			Domain:    "sums",
			ProofBody: "intro f g n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherSum, ih]\n  omega",
		},
		{
			Name:      "noether_sum_scale",
			Statement: "∀ (c : Nat) (f : Nat → Nat) (n : Nat), noetherSum (fun k => c * f k) n = c * noetherSum f n",
			Domain:    "sums",
			ProofBody: "intro c f n\ninduction n with\n| zero => simp [noetherSum]\n| succ k ih =>\n  simp only [noetherSum, ih]\n  rw [Nat.mul_add]",
		},
		{
			Name:      "noether_sum_mul_fact",
			Statement: "∀ n : Nat, noetherSum (fun k => k * noetherFact k) n + 1 = noetherFact n",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherSum, noetherFact]\n  have h1 : (k + 1) * noetherFact k = k * noetherFact k + noetherFact k := by\n    rw [Nat.add_mul, Nat.one_mul]\n  omega",
		},
		{
			Name:      "noether_cauchy_schwarz_2d_int",
			Statement: "∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)",
			Domain:    "int",
			ProofBody: "intro a b c d\nhave hsq := noether_int_sq_nonneg (a * d - b * c)\nhave hexp : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) = (a * d - b * c) * (a * d - b * c) := by\n  have h1 : (a * a + b * b) * (c * c + d * d) = a * a * (c * c) + a * a * (d * d) + (b * b * (c * c) + b * b * (d * d)) := by\n    rw [Int.add_mul, Int.mul_add, Int.mul_add]\n  have h2 : (a * c + b * d) * (a * c + b * d) = a * c * (a * c) + a * c * (b * d) + (b * d * (a * c) + b * d * (b * d)) := by\n    rw [Int.add_mul, Int.mul_add, Int.mul_add]\n  have h3 : (a * d - b * c) * (a * d - b * c) = a * d * (a * d) - a * d * (b * c) - (b * c * (a * d) - b * c * (b * c)) := by\n    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n  have m1 : a * a * (c * c) = a * c * (a * c) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  have m2 : b * b * (d * d) = b * d * (b * d) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  have m3 : a * a * (d * d) = a * d * (a * d) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  have m4 : b * b * (c * c) = b * c * (b * c) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  have m5 : a * c * (b * d) = a * d * (b * c) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  have m6 : b * d * (a * c) = b * c * (a * d) := by simp only [Int.mul_comm, Int.mul_left_comm]\n  omega\nomega",
		},
		{
			Name:      "noether_nat_quartic_sym",
			Statement: "∀ a b c : Nat, a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4",
			Domain:    "algebra",
			ProofBody: "intro a b c\nhave h1 := noether_3var_quad_nat (a * a) (b * b) (c * c)\nhave h2 := noether_3var_quad_nat (a * b) (b * c) (c * a)\nhave hp : ∀ x : Nat, x ^ 4 = x * x * (x * x) := by\n  intro x\n  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]\nrw [hp a, hp b, hp c]\nhave e1 : a * b * (a * b) = a * a * (b * b) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\nhave e2 : b * c * (b * c) = b * b * (c * c) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\nhave e3 : c * a * (c * a) = c * c * (a * a) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\nhave hL : a * b * c * (a + b + c) = a * b * (b * c) + b * c * (c * a) + c * a * (a * b) := by\n  rw [Nat.mul_add, Nat.mul_add]\n  have t1 : a * b * c * a = c * a * (a * b) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\n  have t2 : a * b * c * b = a * b * (b * c) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\n  have t3 : a * b * c * c = b * c * (c * a) := by simp only [Nat.mul_comm, Nat.mul_left_comm]\n  omega\nomega",
		},
		// Combinatorics & Recurrences (Stair 21, zero Mathlib)
		{
			Name:      "noether_choose_zero",
			Statement: "∀ n : Nat, noetherChoose n 0 = 1",
			Domain:    "combinatorics",
			ProofBody: "intro n\ncases n <;> rfl",
		},
		{
			Name:      "noether_choose_gt_zero",
			Statement: "∀ n k : Nat, n < k → noetherChoose n k = 0",
			Domain:    "combinatorics",
			ProofBody: "intro n\ninduction n with\n| zero =>\n  intro k hk\n  cases k with\n  | zero => omega\n  | succ m => rfl\n| succ m ih =>\n  intro k hk\n  cases k with\n  | zero => omega\n  | succ j =>\n    simp only [noetherChoose]\n    rw [ih j (by omega), ih (j + 1) (by omega)]",
		},
		{
			Name:      "noether_choose_self",
			Statement: "∀ n : Nat, noetherChoose n n = 1",
			Domain:    "combinatorics",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherChoose, ih, noether_choose_gt_zero k (k + 1) (by omega)]",
		},
		{
			Name:      "noether_choose_one",
			Statement: "∀ n : Nat, noetherChoose n 1 = n",
			Domain:    "combinatorics",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherChoose, noether_choose_zero, ih]\n  omega",
		},
		{
			Name:      "noether_pascal",
			Statement: "∀ n k : Nat, noetherChoose (n + 1) (k + 1) = noetherChoose n k + noetherChoose n (k + 1)",
			Domain:    "combinatorics",
			ProofBody: "intro n k\nrfl",
		},
		{
			Name:      "noether_sum_choose_pow2",
			Statement: "∀ n : Nat, noetherSum (fun k => noetherChoose n k) (n + 1) = 2 ^ n",
			Domain:    "combinatorics",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ m ih =>\n  have hsplit : ∀ j : Nat, noetherSum (fun k => noetherChoose (m + 1) k) (j + 1) =\n      1 + noetherSum (fun k => noetherChoose m k) j + noetherSum (fun k => noetherChoose m (k + 1)) j := by\n    intro j\n    induction j with\n    | zero => simp [noetherSum, noetherChoose]\n    | succ r ihr =>\n      have hstep : noetherSum (fun k => noetherChoose (m + 1) k) (r + 2) =\n          noetherSum (fun k => noetherChoose (m + 1) k) (r + 1) + noetherChoose (m + 1) (r + 1) := rfl\n      have h1 : noetherSum (fun k => noetherChoose m k) (r + 1) =\n          noetherSum (fun k => noetherChoose m k) r + noetherChoose m r := rfl\n      have h2 : noetherSum (fun k => noetherChoose m (k + 1)) (r + 1) =\n          noetherSum (fun k => noetherChoose m (k + 1)) r + noetherChoose m (r + 1) := rfl\n      rw [hstep, ihr, noether_pascal, h1, h2]\n      omega\n  have hshift : ∀ j : Nat, 1 + noetherSum (fun k => noetherChoose m (k + 1)) j =\n      noetherSum (fun k => noetherChoose m k) (j + 1) := by\n    intro j\n    induction j with\n    | zero => simp [noetherSum, noether_choose_zero]\n    | succ r ihr =>\n      have ha : noetherSum (fun k => noetherChoose m (k + 1)) (r + 1) =\n          noetherSum (fun k => noetherChoose m (k + 1)) r + noetherChoose m (r + 1) := rfl\n      have hb : noetherSum (fun k => noetherChoose m k) (r + 2) =\n          noetherSum (fun k => noetherChoose m k) (r + 1) + noetherChoose m (r + 1) := rfl\n      rw [ha, hb, ← ihr]\n      omega\n  have htop := hsplit (m + 1)\n  have hsh := hshift (m + 1)\n  have hzero : noetherChoose m (m + 1) = 0 := noether_choose_gt_zero m (m + 1) (by omega)\n  have h1 : noetherSum (fun k => noetherChoose m k) (m + 1 + 1) =\n      noetherSum (fun k => noetherChoose m k) (m + 1) + noetherChoose m (m + 1) := rfl\n  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m\n  rw [htop, hpow]\n  omega",
		},
		{
			Name:      "noether_fib_sum",
			Statement: "∀ n : Nat, noetherSum noetherFib (n + 1) + 1 = noetherFib (n + 2)",
			Domain:    "recurrences",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have hstep : noetherSum noetherFib (k + 2) = noetherSum noetherFib (k + 1) + noetherFib (k + 1) := rfl\n  have hf : noetherFib (k + 3) = noetherFib (k + 2) + noetherFib (k + 1) := rfl\n  rw [hstep, hf]\n  omega",
		},
		{
			Name:      "noether_fib_coprime",
			Statement: "∀ n : Nat, Nat.gcd (noetherFib n) (noetherFib (n + 1)) = 1",
			Domain:    "recurrences",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have hf : noetherFib (k + 2) = noetherFib (k + 1) + noetherFib k := rfl\n  rw [hf, Nat.gcd_comm, Nat.add_comm, Nat.gcd_add_self_left]\n  exact ih",
		},
		// Higher-Order Sums, Finite Pigeonhole, Fibonacci Addition & Hockey-Stick (Stair 22, zero Mathlib)
		{
			Name:      "noether_sum_shift_front",
			Statement: "∀ (f : Nat → Nat) (n : Nat), noetherSum f (n + 1) = f 0 + noetherSum (fun k => f (k + 1)) n",
			Domain:    "sums",
			ProofBody: "intro f n\ninduction n with\n| zero => simp [noetherSum]\n| succ k ih =>\n  have h1 : noetherSum f (k + 2) = noetherSum f (k + 1) + f (k + 1) := rfl\n  have h2 : noetherSum (fun j => f (j + 1)) (k + 1) = noetherSum (fun j => f (j + 1)) k + f (k + 1) := rfl\n  rw [h1, h2, ih]\n  omega",
		},
		{
			Name:      "noether_sum_congr_lt",
			Statement: "∀ (f g : Nat → Nat) (n : Nat), (∀ k : Nat, k < n → f k = g k) → noetherSum f n = noetherSum g n",
			Domain:    "sums",
			ProofBody: "intro f g n h\ninduction n with\n| zero => rfl\n| succ m ih =>\n  simp only [noetherSum]\n  rw [ih (fun k hk => h k (by omega)), h m (by omega)]",
		},
		{
			Name:      "noether_sum_le_sum",
			Statement: "∀ (f g : Nat → Nat) (n : Nat), (∀ k : Nat, k < n → f k ≤ g k) → noetherSum f n ≤ noetherSum g n",
			Domain:    "sums",
			ProofBody: "intro f g n h\ninduction n with\n| zero => simp [noetherSum]\n| succ m ih =>\n  simp only [noetherSum]\n  have h1 := ih (fun k hk => h k (by omega))\n  have h2 := h m (by omega)\n  omega",
		},
		{
			Name:      "noether_pigeonhole_sum",
			Statement: "∀ (f : Nat → Nat) (n c : Nat), n * c < noetherSum f n → ∃ k : Nat, k < n ∧ c < f k",
			Domain:    "pigeonhole",
			ProofBody: "intro f n c hlt\nexact Classical.byContradiction fun hno => by\n  have hle : ∀ k : Nat, k < n → f k ≤ c := fun k hk =>\n    Classical.byContradiction fun hgt => hno ⟨k, hk, by omega⟩\n  have hsum : noetherSum f n ≤ noetherSum (fun _ => c) n := noether_sum_le_sum f (fun _ => c) n hle\n  rw [noether_sum_const] at hsum\n  omega",
		},
		{
			Name:      "noether_fib_add",
			Statement: "∀ m n : Nat, noetherFib (m + n + 1) = noetherFib (m + 1) * noetherFib (n + 1) + noetherFib m * noetherFib n",
			Domain:    "recurrences",
			ProofBody: "intro m n\ninduction n generalizing m with\n| zero => simp [noetherFib]\n| succ k ih =>\n  have h1 : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega\n  rw [h1, ih (m + 1)]\n  have hm : noetherFib (m + 2) = noetherFib (m + 1) + noetherFib m := rfl\n  have hk : noetherFib (k + 2) = noetherFib (k + 1) + noetherFib k := rfl\n  rw [hm, hk, Nat.add_mul, Nat.mul_add]\n  omega",
		},
		{
			Name:      "noether_hockey_stick",
			Statement: "∀ r n : Nat, noetherSum (fun k => noetherChoose (k + r) r) (n + 1) = noetherChoose (n + r + 1) (r + 1)",
			Domain:    "combinatorics",
			ProofBody: "intro r n\ninduction n with\n| zero =>\n  simp only [noetherSum, Nat.zero_add, noether_choose_self]\n| succ m ih =>\n  have hstep : noetherSum (fun k => noetherChoose (k + r) r) (m + 2) =\n      noetherSum (fun k => noetherChoose (k + r) r) (m + 1) + noetherChoose (m + 1 + r) r := rfl\n  rw [hstep, ih]\n  have heq : m + 1 + r = m + r + 1 := by omega\n  rw [heq]\n  have hp : noetherChoose (m + r + 1 + 1) (r + 1) = noetherChoose (m + r + 1) r + noetherChoose (m + r + 1) (r + 1) := rfl\n  rw [hp]\n  omega",
		},
		// Double Summation & Finite Graph Theory Core (Stair 24, zero Mathlib)
		{
			Name:      "noether_sum_swap",
			Statement: "∀ (f : Nat → Nat → Nat) (m n : Nat), noetherSum (fun i => noetherSum (fun j => f i j) n) m = noetherSum (fun j => noetherSum (fun i => f i j) m) n",
			Domain:    "sums",
			ProofBody: "intro f m n\ninduction m with\n| zero =>\n  simp only [noetherSum]\n  symm\n  exact noether_sum_const 0 n\n| succ m ih =>\n  have hl : noetherSum (fun i => noetherSum (fun j => f i j) n) (m + 1) =\n      noetherSum (fun i => noetherSum (fun j => f i j) n) m + noetherSum (fun j => f m j) n := rfl\n  have hr : noetherSum (fun j => noetherSum (fun i => f i j) (m + 1)) n =\n      noetherSum (fun j => noetherSum (fun i => f i j) m + f m j) n := rfl\n  rw [hl, hr, noether_sum_add, ih]",
		},
		{
			Name:      "noether_deg_le",
			Statement: "∀ (adj : Nat → Nat → Bool) (n u : Nat), noetherDeg adj n u ≤ n",
			Domain:    "graph_theory",
			ProofBody: "intro adj n u\nunfold noetherDeg\nhave h := noether_sum_le_sum (fun v => if adj u v then 1 else 0) (fun _ => 1) n (fun v _ => by\n  cases adj u v <;> simp)\nrw [noether_sum_const] at h\nomega",
		},
		{
			Name:      "noether_deg_irrefl_le",
			Statement: "∀ (adj : Nat → Nat → Bool) (n u : Nat), u < n → adj u u = false → noetherDeg adj n u + 1 ≤ n",
			Domain:    "graph_theory",
			ProofBody: "intro adj n u hu hirr\nunfold noetherDeg\ninduction n with\n| zero => omega\n| succ m ih =>\n  simp only [noetherSum]\n  by_cases h : u = m\n  · subst h\n    simp only [hirr, Bool.false_eq_true, ↓reduceIte]\n    have hle := noether_deg_le adj u u\n    unfold noetherDeg at hle\n    omega\n  · have hum : u < m := by omega\n    have ihm := ih hum\n    cases adj u m <;> simp <;> omega",
		},
		{
			Name:      "noether_handshaking_even",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → noetherDegSum adj n % 2 = 0",
			Domain:    "graph_theory",
			ProofBody: "intro adj n hsym hirr\nunfold noetherDegSum noetherDeg\ninduction n with\n| zero => rfl\n| succ m ih =>\n  have hstep : noetherSum (fun u => noetherSum (fun v => if adj u v then 1 else 0) (m + 1)) (m + 1) =\n      noetherSum (fun u => noetherSum (fun v => if adj u v then 1 else 0) m + (if adj u m then 1 else 0)) m +\n      (noetherSum (fun v => if adj m v then 1 else 0) m + (if adj m m then 1 else 0)) := rfl\n  rw [hstep, noether_sum_add]\n  have hdiag : (if adj m m then 1 else 0) = 0 := by simp [hirr m]\n  have hsym_sum : noetherSum (fun u => if adj u m then 1 else 0) m =\n      noetherSum (fun v => if adj m v then 1 else 0) m :=\n    noether_sum_congr_lt (fun u => if adj u m then 1 else 0) (fun v => if adj m v then 1 else 0) m (fun k _ => by\n      rw [hsym k m])\n  rw [hdiag, hsym_sum]\n  omega",
		},
		{
			Name:      "noether_complete_deg_sum",
			Statement: "∀ n : Nat, noetherDegSum (fun u v => decide (u ≠ v)) n = n * (n - 1)",
			Domain:    "graph_theory",
			ProofBody: "intro n\nunfold noetherDegSum noetherDeg\nhave hdeg : ∀ (m u : Nat), u < m → noetherSum (fun v => if decide (u ≠ v) then 1 else 0) m = m - 1 := by\n  intro m u hu\n  induction m with\n  | zero => omega\n  | succ k ih =>\n    simp only [noetherSum]\n    by_cases h : u = k\n    · subst h\n      have hlt : ∀ j : Nat, j ≤ u → noetherSum (fun v => if decide (u ≠ v) then 1 else 0) j = j := by\n        intro j hj\n        induction j with\n        | zero => rfl\n        | succ r ihr =>\n          simp only [noetherSum]\n          have hne : u ≠ r := by omega\n          have ih' := ihr (by omega)\n          rw [ih']\n          simp [hne]\n      rw [hlt u (Nat.le_refl u)]\n      simp\n    · have ih' := ih (by omega)\n      have hne : u ≠ k := h\n      rw [ih']\n      simp [hne]\n      omega\nhave hsum : ∀ j : Nat, j ≤ n → noetherSum (fun u => noetherSum (fun v => if decide (u ≠ v) then 1 else 0) n) j = j * (n - 1) := by\n  intro j hj\n  induction j with\n  | zero => simp [noetherSum]\n  | succ k ih =>\n    simp only [noetherSum, ih (by omega), hdeg n k (by omega), Nat.succ_mul]\nexact hsum n (Nat.le_refl n)",
		},
		// Prime Structure, Euclid's Lemma & Modular Arithmetic Core (Stair 26, zero Mathlib)
		{
			Name:      "noether_not_prime_of_dvd",
			Statement: "∀ n d : Nat, 1 < d → d < n → d ∣ n → ¬ NoetherPrime n",
			Domain:    "primes",
			ProofBody: "intro n d h1 h2 hd hp\nrcases hp.2 d hd with rfl | rfl <;> omega",
		},
		{
			Name:      "noether_prime_of_fin",
			Statement: "∀ p : Nat, 2 ≤ p → (∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0) → NoetherPrime p",
			Domain:    "primes",
			ProofBody: "intro p hp hnd\nrefine ⟨hp, fun d hd => ?_⟩\nrcases hd with ⟨k, hk⟩\nby_cases hd0 : d = 0\n· subst hd0; simp at hk; omega\nby_cases hd1 : d = 1\n· exact Or.inl hd1\nby_cases hdp : d = p\n· exact Or.inr hdp\nhave hle : d ≤ p := by\n  cases k with\n  | zero => simp at hk; omega\n  | succ m =>\n    have : d * (m + 1) = d * m + d := Nat.mul_succ d m\n    omega\nhave hlt : d < p := by omega\nhave hmod : p % d = 0 := by rw [hk]; exact Nat.mul_mod_right d k\nhave hge2 : 2 ≤ d := by omega\nexact False.elim (hnd ⟨d, hlt⟩ hge2 hmod)",
		},
		{
			Name:      "noether_euclid_lemma",
			Statement: "∀ p a b : Nat, NoetherPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b",
			Domain:    "primes",
			ProofBody: "intro p a b hp hdvd\nhave hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a\nrcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq\n· right\n  exact Nat.Coprime.dvd_of_dvd_mul_left h1 hdvd\n· left\n  rw [← hp_eq]\n  exact Nat.gcd_dvd_right p a",
		},
		{
			Name:      "noether_prime_dvd_pow",
			Statement: "∀ p a k : Nat, NoetherPrime p → p ∣ a ^ k → p ∣ a",
			Domain:    "primes",
			ProofBody: "intro p a k hp hdvd\ninduction k with\n| zero =>\n  simp only [Nat.pow_zero] at hdvd\n  have hle := Nat.le_of_dvd (by decide) hdvd\n  have := hp.1\n  omega\n| succ m ih =>\n  rw [Nat.pow_succ] at hdvd\n  rcases noether_euclid_lemma p (a ^ m) a hp hdvd with h1 | h2\n  · exact ih h1\n  · exact h2",
		},
		{
			Name:      "noether_prime_sq_mod24",
			Statement: "∀ p : Nat, NoetherPrime p → 5 ≤ p → (p * p) % 24 = 1",
			Domain:    "primes",
			ProofBody: "intro p hp h5\nhave h2 : p % 2 ≠ 0 := by\n  intro hmod\n  have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod\n  rcases hp.2 2 hd with h | h <;> omega\nhave h3 : p % 3 ≠ 0 := by\n  intro hmod\n  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod\n  rcases hp.2 3 hd with h | h <;> omega\nhave h24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega\nrcases h24 with h | h | h | h | h | h | h | h <;> simp [Nat.mul_mod, h]",
		},
		{
			Name:      "noether_fermat_little_5",
			Statement: "∀ n : Nat, (n ^ 5) % 5 = n % 5",
			Domain:    "number_theory",
			ProofBody: "intro n\nhave hpow : n ^ 5 = n * n * n * n * n := by simp [Nat.pow_succ, Nat.mul_assoc]\nrw [hpow]\nhave h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega\nrcases h with h | h | h | h | h <;> simp [Nat.mul_mod, h]",
		},
		{
			Name:      "noether_coprime_mul_dvd",
			Statement: "∀ a b c : Nat, Nat.gcd a b = 1 → a ∣ c → b ∣ c → a * b ∣ c",
			Domain:    "divisibility",
			ProofBody: "intro a b c hcop ha hb\nexact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ha hb",
		},
		// Irrationality of sqrt(p), Sum of Squares/Cubes & Graph Handshaking Corollary (Stair 27, zero Mathlib)
		{
			Name:      "noether_sqrt_prime_irrational",
			Statement: "∀ p a b : Nat, NoetherPrime p → a * a = p * (b * b) → a = 0 ∧ b = 0",
			Domain:    "primes",
			ProofBody: "intro p a b hp\nhave hstrong : ∀ m : Nat, ∀ x y : Nat, x ≤ m → x * x = p * (y * y) → x = 0 ∧ y = 0 := by\n  intro m\n  induction m with\n  | zero =>\n    intro x y hxm heq\n    have hx : x = 0 := by omega\n    subst hx\n    have hp0 : 0 < p := by have := hp.1; omega\n    have hyy : y * y = 0 := by\n      cases h : y * y with\n      | zero => rfl\n      | succ k =>\n        have hpos : 0 < p * (k + 1) := Nat.mul_pos hp0 (Nat.succ_pos k)\n        rw [h] at heq\n        omega\n    have hy : y = 0 := by\n      cases y with\n      | zero => rfl\n      | succ r => simp [Nat.mul_succ] at hyy\n    exact ⟨rfl, hy⟩\n  | succ k ih =>\n    intro x y hxk heq\n    by_cases hx0 : x = 0\n    · subst hx0\n      exact ih 0 y (by omega) heq\n    · have hdvd_sq : p ∣ x * x := ⟨y * y, heq⟩\n      have hdvd_x : p ∣ x := by\n        rcases noether_euclid_lemma p x x hp hdvd_sq with h | h <;> exact h\n      rcases hdvd_x with ⟨q, hq⟩\n      have heq2 : p * (q * (p * q)) = p * (y * y) := by\n        have h1 : x * x = p * (q * (p * q)) := by\n          rw [hq, Nat.mul_assoc]\n        omega\n      have hp0 : 0 < p := by have := hp.1; omega\n      have hy_eq : y * y = p * (q * q) := by\n        have hcancel := Nat.eq_of_mul_eq_mul_left hp0 heq2\n        have hcomm : q * (p * q) = p * (q * q) := by\n          rw [Nat.mul_left_comm]\n        rw [hcomm] at hcancel\n        exact hcancel.symm\n      have hylt : y < x := by\n        by_cases hge : x ≤ y\n        · have hsq : x * x ≤ y * y := Nat.mul_le_mul hge hge\n          have hp2 : 2 ≤ p := hp.1\n          have hmul : 2 * (x * x) ≤ p * (y * y) := by\n            have h1 : 2 * (x * x) ≤ p * (x * x) := Nat.mul_le_mul_right (x * x) hp2\n            have h2 : p * (x * x) ≤ p * (y * y) := Nat.mul_le_mul_left p hsq\n            omega\n          have hxpos : 0 < x * x := Nat.mul_pos (by omega) (by omega)\n          omega\n        · omega\n      have ⟨hy0, hq0⟩ := ih y q (by omega) hy_eq\n      exact ⟨by rw [hq, hq0]; simp, hy0⟩\nexact hstrong a a b (Nat.le_refl a)",
		},
		{
			Name:      "noether_sqrt2_irrational",
			Statement: "∀ a b : Nat, a * a = 2 * (b * b) → a = 0 ∧ b = 0",
			Domain:    "primes",
			ProofBody: "intro a b h\nexact noether_sqrt_prime_irrational 2 a b noether_prime_two h",
		},
		{
			Name:      "noether_sum_pow2",
			Statement: "∀ n : Nat, noetherSum (fun k => 2 ^ k) n + 1 = 2 ^ n",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ k ih =>\n  simp only [noetherSum, Nat.pow_succ]\n  omega",
		},
		{
			Name:      "noether_sum_squares",
			Statement: "∀ n : Nat, 6 * noetherSum (fun k => k * k) (n + 1) = n * (n + 1) * (2 * n + 1)",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ m ih =>\n  have hstep : noetherSum (fun k => k * k) (m + 2) = noetherSum (fun k => k * k) (m + 1) + (m + 1) * (m + 1) := rfl\n  rw [hstep, Nat.mul_add, ih]\n  have hL : m * (m + 1) * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =\n      (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by\n    rw [Nat.mul_comm m (m + 1), Nat.mul_assoc (m + 1) m (2 * m + 1),\n        Nat.mul_comm 6 ((m + 1) * (m + 1)), Nat.mul_assoc (m + 1) (m + 1) 6,\n        Nat.mul_comm (m + 1) 6, ← Nat.mul_add]\n  have hR : (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) =\n      (m + 1) * ((m + 2) * (2 * m + 3)) := by\n    have h1 : m + 1 + 1 = m + 2 := by omega\n    have h2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega\n    rw [h1, h2, Nat.mul_assoc]\n  rw [hL, hR]\n  congr 1\n  have hq1 : m * (2 * m + 1) = 2 * (m * m) + m := by\n    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_one]\n  have hq2 : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by\n    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm]\n    have h3 : m * 3 = 3 * m := Nat.mul_comm m 3\n    omega\n  omega",
		},
		{
			Name:      "noether_sum_cubes",
			Statement: "∀ n : Nat, 4 * noetherSum (fun k => k * k * k) (n + 1) = n * n * (n + 1) * (n + 1)",
			Domain:    "sums",
			ProofBody: "intro n\ninduction n with\n| zero => rfl\n| succ m ih =>\n  have hstep : noetherSum (fun k => k * k * k) (m + 2) = noetherSum (fun k => k * k * k) (m + 1) + (m + 1) * (m + 1) * (m + 1) := rfl\n  rw [hstep, Nat.mul_add, ih]\n  have hL : m * m * (m + 1) * (m + 1) + 4 * ((m + 1) * (m + 1) * (m + 1)) =\n      ((m + 1) * (m + 1)) * (m * m + 4 * (m + 1)) := by\n    have ha : m * m * (m + 1) * (m + 1) = ((m + 1) * (m + 1)) * (m * m) := by\n      rw [Nat.mul_assoc (m * m), Nat.mul_comm]\n    have hb : 4 * ((m + 1) * (m + 1) * (m + 1)) = ((m + 1) * (m + 1)) * (4 * (m + 1)) := by\n      rw [Nat.mul_comm 4, Nat.mul_assoc ((m + 1) * (m + 1)), Nat.mul_comm (m + 1) 4]\n    rw [ha, hb, ← Nat.mul_add]\n  have hR : (m + 1) * (m + 1) * (m + 1 + 1) * (m + 1 + 1) =\n      ((m + 1) * (m + 1)) * ((m + 2) * (m + 2)) := by\n    have h1 : m + 1 + 1 = m + 2 := by omega\n    rw [h1, Nat.mul_assoc]\n  rw [hL, hR]\n  congr 1\n  have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by\n    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 2]\n    omega\n  omega",
		},
		{
			Name:      "noether_simple_deg_sum_le",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u : Nat, adj u u = false) → noetherDegSum adj n ≤ n * (n - 1)",
			Domain:    "graph_theory",
			ProofBody: "intro adj n hirr\nunfold noetherDegSum\nhave h := noether_sum_le_sum (fun u => noetherDeg adj n u) (fun _ => n - 1) n (fun u hu => by\n  have h1 := noether_deg_irrefl_le adj n u hu (hirr u)\n  omega)\nrw [noether_sum_const] at h\nexact h",
		},
		{
			Name:      "noether_even_odd_deg_count",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → noetherSum (fun u => noetherDeg adj n u % 2) n % 2 = 0",
			Domain:    "graph_theory",
			ProofBody: "intro adj n hsym hirr\nhave hmod : ∀ (f : Nat → Nat) (m : Nat), noetherSum (fun k => f k % 2) m % 2 = noetherSum f m % 2 := by\n  intro f m\n  induction m with\n  | zero => rfl\n  | succ k ih =>\n    simp only [noetherSum]\n    omega\nrw [hmod]\nexact noether_handshaking_even adj n hsym hirr",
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

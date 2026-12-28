/-!
# Beal's Conjecture, Odd Perfect Numbers, and Brocard's Problem — Modular Filters

Pure core Lean 4.37.1 modular obstructions and algebraic parity filters for three
classic open number-theory frontiers:

1. **Beal's Conjecture** (`OPEN_UNSOLVED`):
   Modular obstructions modulo `9` (for cubes and cube-multiples `a^(3x) + b^(3y) = c^(3z)`),
   modulo `16` (for fourth powers), and modulo `5` (for fourth powers).
2. **Odd Perfect Numbers** (`OPEN_UNSOLVED`):
   Euler's parity and mod-4 core on the geometric divisor-sum `geomSum p e = ∑_{i=0}^{e} p^i`,
   showing that:
   - for any odd `p`, `geomSum p (2*k)` is odd;
   - for `p ≡ 3 (mod 4)`, `4 ∣ geomSum p (2*k + 1)` (forcing even exponents for `3 (mod 4)` primes);
   - for `p ≡ 1 (mod 4)`, `geomSum p m ≡ m + 1 (mod 4)`, so `geomSum p (4*k + 1) ≡ 2 (mod 4)`
     (the unique Euler special-prime residue class) while `4 ∣ geomSum p (4*k + 3)`.
3. **Brocard's Problem** (`n! + 1 = m^2`, `OPEN_UNSOLVED`):
   Modular filters showing `10 ∣ n!` for `n ≥ 5` (forcing `m % 10 ∈ {1, 9}`) and
   `24 ∣ n!` for `n ≥ 4` (forcing `m^2 ≡ 1 (mod 24)`).

All three problems remain `OPEN_UNSOLVED`; this module provides machine-checked
partial modular obstructions with zero Mathlib and zero custom axioms.
-/

namespace NoetherSubstrate.BealAndOddPerfect

/-! ## Helper modular power lemma -/

private theorem pow_mod_eq (a n m : Nat) : a ^ n % m = (a % m) ^ n % m := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      a ^ (k + 1) % m = (a ^ k * a) % m := by rw [Nat.pow_succ]
      _ = ((a ^ k % m) * (a % m)) % m := by rw [Nat.mul_mod]
      _ = (((a % m) ^ k % m) * (a % m)) % m := by rw [ih]
      _ = (((a % m) ^ k % m) * ((a % m) % m)) % m := by rw [Nat.mod_mod]
      _ = ((a % m) ^ k * (a % m)) % m := by rw [← Nat.mul_mod]
      _ = (a % m) ^ (k + 1) % m := by rw [Nat.pow_succ]

private theorem pow_mod3_zero_imp_mod3_zero (a k : Nat) (h : a ^ k % 3 = 0) : a % 3 = 0 := by
  induction k with
  | zero =>
    simp at h
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod] at h
    by_cases ha : a % 3 = 0
    · exact ha
    · have hpow : a ^ n % 3 = 0 := by
        have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h1 with hr | hr <;> rw [hr] at h <;> omega
      exact ih hpow

/-! ## 1. Beal's Conjecture Modular Obstructions (`OPEN_UNSOLVED`) -/

/-- Every natural cube is congruent to `0`, `1`, or `8` modulo `9`. -/
theorem cube_mod9_cases (a : Nat) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  rw [pow_mod_eq]
  have hr : a % 9 < 9 := Nat.mod_lt a (by omega)
  revert hr
  generalize a % 9 = r
  intro hr
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => omega

private theorem cube_mod9_zero_imp_mod3_zero {a : Nat} (h : a ^ 3 % 9 = 0) : a % 3 = 0 := by
  rw [pow_mod_eq] at h
  have hr : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨
            a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases hr with r | r | r | r | r | r | r | r | r
  · omega
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h

/-- If `a^3 + b^3 = c^3`, then at least one of `a`, `b`, `c` is divisible by `3`.
(Beal's Conjecture remains `OPEN_UNSOLVED`.) -/
theorem beal_cube_mod9_forces_div3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) :
    a % 3 = 0 ∨ b % 3 = 0 ∨ c % 3 = 0 := by
  rcases cube_mod9_cases a with ha | ha | ha
  · exact Or.inl (cube_mod9_zero_imp_mod3_zero ha)
  · rcases cube_mod9_cases b with hb | hb | hb
    · exact Or.inr (Or.inl (cube_mod9_zero_imp_mod3_zero hb))
    · rcases cube_mod9_cases c with hc | hc | hc
      · exact Or.inr (Or.inr (cube_mod9_zero_imp_mod3_zero hc))
      · omega
      · omega
    · rcases cube_mod9_cases c with hc | hc | hc
      · exact Or.inr (Or.inr (cube_mod9_zero_imp_mod3_zero hc))
      · omega
      · omega
  · rcases cube_mod9_cases b with hb | hb | hb
    · exact Or.inr (Or.inl (cube_mod9_zero_imp_mod3_zero hb))
    · rcases cube_mod9_cases c with hc | hc | hc
      · exact Or.inr (Or.inr (cube_mod9_zero_imp_mod3_zero hc))
      · omega
      · omega
    · rcases cube_mod9_cases c with hc | hc | hc
      · exact Or.inr (Or.inr (cube_mod9_zero_imp_mod3_zero hc))
      · omega
      · omega

/-- If `a^(3x) + b^(3y) = c^(3z)` with `x, y, z ≥ 1`, then at least one of `a`, `b`, `c`
is divisible by `3`. (Beal's Conjecture remains `OPEN_UNSOLVED`.) -/
theorem beal_general_cube_multiple_mod9 (a b c x y z : Nat)
    (_hx : x ≥ 1) (_hy : y ≥ 1) (_hz : z ≥ 1)
    (h : a ^ (3 * x) + b ^ (3 * y) = c ^ (3 * z)) :
    a % 3 = 0 ∨ b % 3 = 0 ∨ c % 3 = 0 := by
  have h' : (a ^ x) ^ 3 + (b ^ y) ^ 3 = (c ^ z) ^ 3 := by
    have h1 : a ^ (3 * x) = (a ^ x) ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]
    have h2 : b ^ (3 * y) = (b ^ y) ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]
    have h3 : c ^ (3 * z) = (c ^ z) ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [← h1, ← h2, ← h3]
    exact h
  rcases beal_cube_mod9_forces_div3 (a ^ x) (b ^ y) (c ^ z) h' with ha | hb | hc
  · exact Or.inl (pow_mod3_zero_imp_mod3_zero a x ha)
  · exact Or.inr (Or.inl (pow_mod3_zero_imp_mod3_zero b y hb))
  · exact Or.inr (Or.inr (pow_mod3_zero_imp_mod3_zero c z hc))

/-- Every natural fourth power is congruent to `0` or `1` modulo `16`. -/
theorem fourth_pow_mod16_cases (a : Nat) : a ^ 4 % 16 = 0 ∨ a ^ 4 % 16 = 1 := by
  rw [pow_mod_eq]
  have hr : a % 16 < 16 := Nat.mod_lt a (by omega)
  revert hr
  generalize a % 16 = r
  intro hr
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem fourth_pow_mod16_zero_imp_even {a : Nat} (h : a ^ 4 % 16 = 0) : a % 2 = 0 := by
  rw [pow_mod_eq] at h
  have hr : a % 16 = 0 ∨ a % 16 = 1 ∨ a % 16 = 2 ∨ a % 16 = 3 ∨
            a % 16 = 4 ∨ a % 16 = 5 ∨ a % 16 = 6 ∨ a % 16 = 7 ∨
            a % 16 = 8 ∨ a % 16 = 9 ∨ a % 16 = 10 ∨ a % 16 = 11 ∨
            a % 16 = 12 ∨ a % 16 = 13 ∨ a % 16 = 14 ∨ a % 16 = 15 := by omega
  rcases hr with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h
  · omega
  · rw [r] at h; simp at h

/-- If `a^4 + b^4 = c^4`, then at least one of `a`, `b`, `c` is even.
(Beal's Conjecture remains `OPEN_UNSOLVED`.) -/
theorem beal_fourth_pow_mod16_forces_even (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) :
    a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
  rcases fourth_pow_mod16_cases a with ha | ha
  · exact Or.inl (fourth_pow_mod16_zero_imp_even ha)
  · rcases fourth_pow_mod16_cases b with hb | hb
    · exact Or.inr (Or.inl (fourth_pow_mod16_zero_imp_even hb))
    · rcases fourth_pow_mod16_cases c with hc | hc
      · exact Or.inr (Or.inr (fourth_pow_mod16_zero_imp_even hc))
      · omega

/-- Every natural fourth power is congruent to `0` or `1` modulo `5`. -/
theorem fourth_pow_mod5_cases (a : Nat) : a ^ 4 % 5 = 0 ∨ a ^ 4 % 5 = 1 := by
  rw [pow_mod_eq]
  have hr : a % 5 < 5 := Nat.mod_lt a (by omega)
  revert hr
  generalize a % 5 = r
  intro hr
  match r with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

private theorem fourth_pow_mod5_zero_imp_div5 {a : Nat} (h : a ^ 4 % 5 = 0) : a % 5 = 0 := by
  rw [pow_mod_eq] at h
  have hr : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases hr with r | r | r | r | r
  · exact r
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h
  · rw [r] at h; simp at h

/-- If `a^4 + b^4 = c^4`, then at least one of `a`, `b`, `c` is divisible by `5`.
(Beal's Conjecture remains `OPEN_UNSOLVED`.) -/
theorem beal_fourth_pow_mod5_forces_div5 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) :
    a % 5 = 0 ∨ b % 5 = 0 ∨ c % 5 = 0 := by
  rcases fourth_pow_mod5_cases a with ha | ha
  · exact Or.inl (fourth_pow_mod5_zero_imp_div5 ha)
  · rcases fourth_pow_mod5_cases b with hb | hb
    · exact Or.inr (Or.inl (fourth_pow_mod5_zero_imp_div5 hb))
    · rcases fourth_pow_mod5_cases c with hc | hc
      · exact Or.inr (Or.inr (fourth_pow_mod5_zero_imp_div5 hc))
      · omega

/-! ## 2. Odd Perfect Numbers — Euler Parity/Mod-4 Core (`OPEN_UNSOLVED`) -/

/-- Geometric divisor-sum `geomSum p k = 1 + p + p^2 + ... + p^k = σ(p^k)` for prime `p`. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => geomSum p k + p ^ (k + 1)

private theorem odd_pow_mod2 (p n : Nat) (hp : p % 2 = 1) : p ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

/-- For odd `p`, `geomSum p (2 * k)` is always odd.
(Odd Perfect Numbers remain `OPEN_UNSOLVED`.) -/
theorem geomSum_odd_even_exp_odd (p k : Nat) (hp : p % 2 = 1) :
    geomSum p (2 * k) % 2 = 1 := by
  induction k with
  | zero => simp [geomSum]
  | succ n ih =>
    have hstep : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [hstep, geomSum, geomSum]
    have h1 := odd_pow_mod2 p (2 * n + 1) hp
    have h2 := odd_pow_mod2 p (2 * n + 1 + 1) hp
    omega

private theorem mod4_eq3_pow_even (p n : Nat) (hp : p % 4 = 3) :
    p ^ (2 * n) % 4 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hstep, Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (p ^ (2 * k)), ih, hp]

private theorem mod4_eq3_pow_odd (p n : Nat) (hp : p % 4 = 3) :
    p ^ (2 * n + 1) % 4 = 3 := by
  rw [Nat.pow_succ, Nat.mul_mod, mod4_eq3_pow_even p n hp, hp]

/-- For `p ≡ 3 (mod 4)`, `geomSum p (2 * k + 1)` is divisible by `4`.
Hence no `3 (mod 4)` prime can divide an odd perfect number to an odd exponent.
(Odd Perfect Numbers remain `OPEN_UNSOLVED`.) -/
theorem geomSum_mod4_eq3_odd_exp_div4 (p k : Nat) (hp : p % 4 = 3) :
    geomSum p (2 * k + 1) % 4 = 0 := by
  induction k with
  | zero =>
    simp [geomSum]
    omega
  | succ n ih =>
    have hstep : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by omega
    rw [hstep, geomSum, geomSum]
    have h1 : p ^ (2 * n + 1 + 1) % 4 = 1 := by
      have heq : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [heq]
      exact mod4_eq3_pow_even p (n + 1) hp
    have h2 : p ^ (2 * n + 2 + 1) % 4 = 3 := by
      have heq : 2 * n + 2 + 1 = 2 * (n + 1) + 1 := by omega
      rw [heq]
      exact mod4_eq3_pow_odd p (n + 1) hp
    omega

private theorem mod4_eq1_pow (p n : Nat) (hp : p % 4 = 1) : p ^ n % 4 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

/-- For `p ≡ 1 (mod 4)`, `geomSum p m ≡ m + 1 (mod 4)`. -/
theorem geomSum_mod4_eq1_general (p m : Nat) (hp : p % 4 = 1) :
    geomSum p m % 4 = (m + 1) % 4 := by
  induction m with
  | zero => simp [geomSum]
  | succ k ih =>
    rw [geomSum]
    have h1 := mod4_eq1_pow p (k + 1) hp
    omega

/-- Euler's special-prime mod-4 residue: for `p ≡ 1 (mod 4)` and odd exponent `4 * k + 1`,
`geomSum p (4 * k + 1) ≡ 2 (mod 4)`.
(Note: for `4 * k + 3`, `geomSum p (4 * k + 3) ≡ 0 (mod 4)` instead, as proved below.
Odd Perfect Numbers remain `OPEN_UNSOLVED`.) -/
theorem geomSum_mod4_eq1_odd_exp_mod4_eq2 (p k : Nat) (hp : p % 4 = 1) :
    geomSum p (4 * k + 1) % 4 = 2 := by
  rw [geomSum_mod4_eq1_general p (4 * k + 1) hp]
  omega

/-- Complementary Euler mod-4 obstruction: for `p ≡ 1 (mod 4)` and odd exponent `4 * k + 3`,
`geomSum p (4 * k + 3) ≡ 0 (mod 4)`, ruling out `4 * k + 3` exponents in odd perfect numbers. -/
theorem geomSum_mod4_eq1_exp_mod4_eq3_div4 (p k : Nat) (hp : p % 4 = 1) :
    geomSum p (4 * k + 3) % 4 = 0 := by
  rw [geomSum_mod4_eq1_general p (4 * k + 3) hp]
  omega

/-! ## 3. Brocard's Problem (`n! + 1 = m^2`) Modular Filter (`OPEN_UNSOLVED`) -/

/-- Factorial `fact n = n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_add5_mod10 (k : Nat) : fact (k + 5) % 10 = 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hstep : n + 1 + 5 = (n + 5) + 1 := by omega
    rw [hstep, fact, Nat.mul_mod, ih]
    simp

/-- For every `n ≥ 5`, `10 ∣ n!`. (Brocard's Problem remains `OPEN_UNSOLVED`.) -/
theorem fact_div_by_10_ge5 (n : Nat) (hn : n ≥ 5) : fact n % 10 = 0 := by
  have hk : n = (n - 5) + 5 := by omega
  rw [hk]
  exact fact_add5_mod10 (n - 5)

/-- Any Brocard solution `n! + 1 = m^2` with `n ≥ 5` must satisfy `m % 10 = 1 ∨ m % 10 = 9`.
(Brocard's Problem remains `OPEN_UNSOLVED`.) -/
theorem brocard_ge5_last_digit (n m : Nat) (hn : n ≥ 5) (h : fact n + 1 = m * m) :
    m % 10 = 1 ∨ m % 10 = 9 := by
  have hf := fact_div_by_10_ge5 n hn
  have hsq : (m * m) % 10 = 1 := by omega
  rw [Nat.mul_mod] at hsq
  have hr : m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 2 ∨ m % 10 = 3 ∨ m % 10 = 4 ∨
            m % 10 = 5 ∨ m % 10 = 6 ∨ m % 10 = 7 ∨ m % 10 = 8 ∨ m % 10 = 9 := by omega
  rcases hr with r | r | r | r | r | r | r | r | r | r
  · rw [r] at hsq; simp at hsq
  · exact Or.inl r
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · rw [r] at hsq; simp at hsq
  · exact Or.inr r

private theorem fact_add4_mod24 (k : Nat) : fact (k + 4) % 24 = 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hstep : n + 1 + 4 = (n + 4) + 1 := by omega
    rw [hstep, fact, Nat.mul_mod, ih]
    simp

/-- For every `n ≥ 4`, `24 ∣ n!`. (Brocard's Problem remains `OPEN_UNSOLVED`.) -/
theorem fact_div_by_24_ge4 (n : Nat) (hn : n ≥ 4) : fact n % 24 = 0 := by
  have hk : n = (n - 4) + 4 := by omega
  rw [hk]
  exact fact_add4_mod24 (n - 4)

/-- Any Brocard solution `n! + 1 = m^2` with `n ≥ 4` must satisfy `(m * m) % 24 = 1`.
(Brocard's Problem remains `OPEN_UNSOLVED`.) -/
theorem brocard_ge4_sq_mod24 (n m : Nat) (hn : n ≥ 4) (h : fact n + 1 = m * m) :
    (m * m) % 24 = 1 := by
  have hf := fact_div_by_24_ge4 n hn
  omega

end NoetherSubstrate.BealAndOddPerfect

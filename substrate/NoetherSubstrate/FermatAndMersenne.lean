/-!
# Fermat and Mersenne Number Theory Substrate

Pure core Lean 4.37.1 formalization of elementary structural theorems for
Fermat numbers `F_n = 2^(2^n) + 1` and Mersenne numbers `M_n = 2^n - 1`,
including Euler's 1732 factorization `F_5 = 641 * 6700417` and the algebraic
divisibility `M_a ∣ M_(a * b)`.

**Status note:** Fermat primality beyond `F_4` (whether any `F_n` for `n ≥ 5`
is prime) and the infinitude of Mersenne primes both remain `OPEN_UNSOLVED`.
-/

namespace NoetherSubstrate.FermatAndMersenne

/-- The `n`-th Fermat number `F_n = 2^(2^n) + 1`. -/
def fermat (n : Nat) : Nat := 2 ^ (2 ^ n) + 1

/-- The `n`-th Mersenne number `M_n = 2^n - 1`. -/
def mersenne (n : Nat) : Nat := 2 ^ n - 1

private theorem pow4_mod3_eq1 (m : Nat) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Every Fermat number `F_n` is odd. -/
theorem fermat_odd (n : Nat) : fermat n % 2 = 1 := by
  unfold fermat
  have hpos : 2 ^ n ≥ 1 := Nat.one_le_two_pow
  have hsub : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Every Fermat number satisfies `F_n ≥ 3`. -/
theorem fermat_ge_three (n : Nat) : fermat n ≥ 3 := by
  unfold fermat
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) h1
  omega

/-- Pure `Nat` Fermat recurrence: `F_(n+1) - 1 = (F_n - 1)^2`. -/
theorem fermat_recurrence (n : Nat) :
    fermat (n + 1) - 1 = (fermat n - 1) * (fermat n - 1) := by
  unfold fermat
  have hadd : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [Nat.pow_succ]
    omega
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hadd, Nat.pow_add]

/-- For every `n ≥ 1`, `F_n ≡ 2 (mod 3)`. -/
theorem fermat_mod3_eq2 (n : Nat) (hn : n ≥ 1) : fermat n % 3 = 2 := by
  unfold fermat
  cases n with
  | zero => omega
  | succ k =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 4 ^ (2 ^ k) := by
      have hexp : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      rw [hexp, Nat.pow_mul]
    rw [hpow]
    have h4 := pow4_mod3_eq1 (2 ^ k)
    omega

/-- Euler's 1732 factorization disproving Fermat's conjecture:
    `F_5 = 2^32 + 1 = 641 * 6700417`. -/
theorem fermat_5_euler_factor : fermat 5 = 641 * 6700417 := by
  have h2_4 : (2 : Nat) ^ 4 = 16 := rfl
  have h2_8 : (2 : Nat) ^ 8 = 256 := by
    calc (2 : Nat) ^ 8 = 2 ^ (4 + 4) := rfl
      _ = 2 ^ 4 * 2 ^ 4 := Nat.pow_add 2 4 4
      _ = 16 * 16 := by rw [h2_4]
      _ = 256 := rfl
  have h2_16 : (2 : Nat) ^ 16 = 65536 := by
    calc (2 : Nat) ^ 16 = 2 ^ (8 + 8) := rfl
      _ = 2 ^ 8 * 2 ^ 8 := Nat.pow_add 2 8 8
      _ = 256 * 256 := by rw [h2_8]
      _ = 65536 := rfl
  have h2_32 : (2 : Nat) ^ 32 = 65536 * 65536 := by
    calc (2 : Nat) ^ 32 = 2 ^ (16 + 16) := rfl
      _ = 2 ^ 16 * 2 ^ 16 := Nat.pow_add 2 16 16
      _ = 65536 * 65536 := by rw [h2_16]
  unfold fermat
  have h5 : (2 : Nat) ^ 5 = 32 := rfl
  rw [h5, h2_32]

/-- Every Mersenne number `M_n` with `n ≥ 1` is odd. -/
theorem mersenne_odd (n : Nat) (hn : n ≥ 1) : mersenne n % 2 = 1 := by
  unfold mersenne
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Every Mersenne number `M_n` with `n ≥ 3` satisfies `M_n ≡ 7 (mod 8)`. -/
theorem mersenne_mod8_eq7 (n : Nat) (hn : n ≥ 3) : mersenne n % 8 = 7 := by
  unfold mersenne
  have hsub : n = (n - 3) + 3 := by omega
  rw [hsub, Nat.pow_add]
  have h8 : (2 : Nat) ^ 3 = 8 := rfl
  rw [h8]
  have hpos : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
  omega

/-- Algebraic divisibility: `M_a ∣ M_(a * b)` for all `a, b : Nat`. -/
theorem mersenne_div_mul (a b : Nat) : mersenne a ∣ mersenne (a * b) := by
  induction b with
  | zero =>
    unfold mersenne
    rw [Nat.mul_zero]
    exact Nat.dvd_zero _
  | succ k ih =>
    have hstep : mersenne (a * (k + 1)) = 2 ^ (a * k) * mersenne a + mersenne (a * k) := by
      unfold mersenne
      have hm : a * (k + 1) = a * k + a := Nat.mul_succ a k
      rw [hm, Nat.pow_add]
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (a * k) := Nat.one_le_two_pow
      have hdist : 2 ^ (a * k) * (2 ^ a - 1) = 2 ^ (a * k) * 2 ^ a - 2 ^ (a * k) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ (a * k) ≤ 2 ^ (a * k) * 2 ^ a := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hstep]
    exact Nat.dvd_add (Nat.dvd_mul_left (mersenne a) (2 ^ (a * k))) ih

/-- If the exponent `a * b` is composite (`a ≥ 2, b ≥ 2`), then `M_a` is a
    nontrivial proper divisor witness proving `M_(a * b)` is composite. -/
theorem mersenne_prime_exp_composite_witness (a b : Nat) (ha : a ≥ 2) (hb : b ≥ 2) :
    ∃ d : Nat, 1 < d ∧ d < mersenne (a * b) ∧ d ∣ mersenne (a * b) := by
  refine ⟨mersenne a, ?_, ?_, mersenne_div_mul a b⟩
  · unfold mersenne
    have h1 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    omega
  · unfold mersenne
    have hlt_exp : a < a * b := by
      calc a = a * 1 := (Nat.mul_one a).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hlt_pow : 2 ^ a < 2 ^ (a * b) := Nat.pow_lt_pow_right (by omega) hlt_exp
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega

end NoetherSubstrate.FermatAndMersenne

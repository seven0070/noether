namespace NoetherSubstrate.NumberTheory

/-- Elementary primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- If `d ∣ a`, then `d ∣ a + b` if and only if `d ∣ b`. -/
theorem dvd_add_iff_right_nat {d a b : Nat} (h : d ∣ a) : d ∣ a + b ↔ d ∣ b := by
  exact Nat.dvd_add_right h

/-- If `d ∣ a`, then `d ∣ a * b`. -/
theorem dvd_mul_of_dvd_left_nat {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a * b := by
  exact Nat.dvd_mul_right_of_dvd h b

/-- Coprimality expressed as `Nat.gcd a b = 1` is symmetric. -/
theorem coprime_gcd_eq_one_symm {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd b a = 1 := by
  rw [Nat.gcd_comm]
  exact h

/-- The square of any even natural number is congruent to `0` modulo `4`. -/
theorem even_sq_mod4 {n : Nat} (h : n % 2 = 0) : (n * n) % 4 = 0 := by
  rw [Nat.mul_mod]
  have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h4 with h4 | h4 <;> simp [h4]

/-- The square of any odd natural number is congruent to `1` modulo `8`. -/
theorem odd_sq_mod8 {n : Nat} (h : n % 2 = 1) : (n * n) % 8 = 1 := by
  rw [Nat.mul_mod]
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8 <;> simp [h8]

/-- Fermat recurrence divisibility step: `F_n = 2^(2^n) + 1` divides `F_{n+1} - 2 = 2^(2^(n+1)) - 1`. -/
theorem fermat_step_dvd_next_minus_two (n : Nat) :
    (2 ^ (2 ^ n) + 1) ∣ (2 ^ (2 ^ (n + 1)) - 1) := by
  refine ⟨2 ^ (2 ^ n) - 1, ?_⟩
  have hpow : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_pow _ _ (by omega)
  rw [hpow]
  have hmul : ∀ x : Nat, 1 ≤ x → (x + 1) * (x - 1) = x * x - 1 := by
    intro x hx
    cases x with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      calc
        (k + 1 + 1) * k = k * k + 2 * k := by grind
        _ = (k + 1) * (k + 1) - 1 := by grind
  exact (hmul (2 ^ (2 ^ n)) hpos).symm

/-- Every prime natural number is at least `2`. -/
theorem isPrime_ge2 {p : Nat} (hp : IsPrime p) : 2 ≤ p :=
  hp.1

/-- A natural number with a nontrivial proper divisor is not prime. -/
theorem not_prime_of_factor {n d : Nat} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ IsPrime n := by
  intro hp
  rcases hp.2 d hdvd with rfl | rfl <;> omega

end NoetherSubstrate.NumberTheory

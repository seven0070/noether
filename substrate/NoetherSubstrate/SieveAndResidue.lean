namespace NoetherSubstrate.SieveAndResidue

/-- Standard Collatz step: `n / 2` if `n` is even, `3 * n + 1` if `n` is odd. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Accelerated Terras (Collatz) step: `n / 2` if `n` is even, `(3 * n + 1) / 2` if `n` is odd. -/
def terrasStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Any positive even natural number strictly decreases under one Terras step. -/
theorem terras_even_lt : ∀ n : Nat, n ≥ 1 → n % 2 = 0 → terrasStep n < n := by
  intro n h1 h2
  simp [terrasStep, h2]
  omega

/-- Any odd natural number maps to an even natural number under one Collatz step. -/
theorem collatz_odd_even_next : ∀ n : Nat, n % 2 = 1 → (collatzStep n) % 2 = 0 := by
  intro n h
  have hne : n % 2 ≠ 0 := by omega
  simp [collatzStep, hne]
  omega

/-- Any natural number congruent to `1 (mod 4)` maps to an even number under one Terras step. -/
theorem terras_mod4_eq1_step_even : ∀ n : Nat, n % 4 = 1 → (terrasStep n) % 2 = 0 := by
  intro n h
  have hne : n % 2 ≠ 0 := by omega
  simp [terrasStep, hne]
  omega

/-- Any natural number `n ≥ 2` with `n ≡ 1 (mod 4)` strictly decreases after two Terras steps. -/
theorem terras_mod4_eq1_two_step_lt :
    ∀ n : Nat, n ≥ 2 → n % 4 = 1 → terrasStep (terrasStep n) < n := by
  intro n h2 h4
  have hodd : n % 2 ≠ 0 := by omega
  have hstep1 : terrasStep n = (3 * n + 1) / 2 := by simp [terrasStep, hodd]
  have heven : ((3 * n + 1) / 2) % 2 = 0 := by omega
  rw [hstep1]
  simp [terrasStep, heven]
  omega

/-- Erdős–Straus cleared-denominator identity for even `n = 2 * k` (`k ≥ 1`):
`4 / (2k) = 1 / k + 1 / (k + 1) + 1 / (k * (k + 1))`. -/
theorem erdos_straus_even_identity (k : Nat) (hk : 1 ≤ k) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = (2 * k) * (y * z + x * z + x * y) := by
  refine ⟨k, k + 1, k * (k + 1), by omega, by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

/-- Erdős–Straus cleared-denominator identity for `n = 4 * k + 3`:
`4 / (4k + 3) = 1 / (k + 1) + 1 / (m + 1) + 1 / (m * (m + 1))` where `m = (k + 1) * (4k + 3)`. -/
theorem erdos_straus_mod4_eq3_identity (k : Nat) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = (4 * k + 3) * (y * z + x * z + x * y) := by
  let m := (k + 1) * (4 * k + 3)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  refine ⟨k + 1, m + 1, m * (m + 1), by omega, by omega, Nat.mul_pos hm (by omega), ?_⟩
  dsimp only [m]
  grind

/-- Erdős–Straus cleared-denominator identity for `n = 3 * k + 2`:
`4 / (3k + 2) = 1 / (k + 1) + 1 / (3k + 2) + 1 / ((k + 1) * (3k + 2))`. -/
theorem erdos_straus_mod3_eq2_identity (k : Nat) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = (3 * k + 2) * (y * z + x * z + x * y) := by
  refine ⟨k + 1, 3 * k + 2, (k + 1) * (3 * k + 2), by omega, by omega,
    Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

/-- Every square is congruent to `0` or `1` modulo `4`. -/
theorem sq_mod4_zero_or_one (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]

/-- Every square is congruent to `0` or `1` modulo `3`. -/
theorem sq_mod3_zero_or_one (n : Nat) : (n * n) % 3 = 0 ∨ (n * n) % 3 = 1 := by
  rw [Nat.mul_mod]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h]

/-- No sum of two squares is congruent to `3` modulo `4`. -/
theorem sum_two_sq_not_mod4_eq3 (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have ha := sq_mod4_zero_or_one a
  have hb := sq_mod4_zero_or_one b
  omega

/-- Complete residue-class covering modulo `6`: every natural number is divisible by `2` or `3`,
or congruent to `1` or `5` modulo `6`. -/
theorem covering_mod6_complete (n : Nat) :
    n % 2 = 0 ∨ n % 3 = 0 ∨ n % 6 = 1 ∨ n % 6 = 5 := by
  omega

end NoetherSubstrate.SieveAndResidue

namespace NoetherSubstrate.AnalysisRat

/-- Epsilon-N convergence of a rational sequence `a : Nat → Rat` to a limit `L : Rat`. -/
def TendstoRat (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Rat.abs (a n - L) < ε

/-- Absolute value of a rational number is nonnegative. -/
theorem rat_abs_nonneg (x : Rat) : 0 ≤ Rat.abs x :=
  Rat.abs_nonneg

/-- Absolute value is invariant under negation. -/
theorem rat_abs_neg (x : Rat) : Rat.abs (-x) = Rat.abs x :=
  Rat.abs_neg

/-- Triangle inequality for rational absolute value. -/
theorem rat_abs_triangle (x y : Rat) : Rat.abs (x + y) ≤ Rat.abs x + Rat.abs y := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

/-- Symmetry of distance `|x - y| = |y - x|` over `Rat`. -/
theorem rat_abs_sub_comm (x y : Rat) : Rat.abs (x - y) = Rat.abs (y - x) :=
  Rat.abs_sub_comm

/-- Archimedean property over `Rat`: for every `ε > 0`, eventually `1 / (n + 1) < ε`. -/
theorem rat_archimedean_inv_lt :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 / ((n : Rat) + 1) < ε := by
  intro ε hε
  refine ⟨ε.den, ?_⟩
  intro n hn
  have hnum : (0 : Int) < ε.num := by
    have h := (Rat.lt_iff 0 ε).mp hε
    simp at h
    exact h
  let r : Rat := ⟨1, n + 1, Nat.succ_ne_zero n, Nat.coprime_one_left (n + 1)⟩
  have h1 : (1 : Rat) / ((n : Rat) + 1) = r := by
    have hpos : (0 : Rat) < (n : Rat) + 1 := by
      have h0 : (0 : Rat) ≤ (n : Rat) := by
        rw [Rat.le_iff]
        simp
      grind
    rw [Rat.div_def, Rat.one_mul]
    have hmul : r * ((n : Rat) + 1) = 1 := by
      have hcast : ((n : Rat) + 1) = ⟨(n + 1 : Int), 1, by omega, by simp⟩ := by
        have hnat : ((n : Rat) + 1) = ((n + 1 : Nat) : Rat) := by grind
        rw [hnat]
        rfl
      rw [hcast, Rat.mul_def]
      simp only [r, Rat.normalize, Rat.maybeNormalize, Int.one_mul, Nat.mul_one]
      have hg : ((n + 1 : Int).natAbs.gcd (n + 1)) = n + 1 := by
        have hna : (n + 1 : Int).natAbs = n + 1 := by omega
        rw [hna, Nat.gcd_self]
      split
      · rename_i h1g
        have hn0 : n = 0 := by omega
        subst hn0
        rfl
      · apply Rat.ext
        · simp only [Int.divExact_eq_ediv, hg]
          exact Int.ediv_self (by omega)
        · simp only [Nat.divExact_eq_div, hg]
          exact Nat.div_self (Nat.succ_pos n)
    have hne : ((n : Rat) + 1) ≠ 0 := by grind
    calc
      ((n : Rat) + 1)⁻¹ = 1 * ((n : Rat) + 1)⁻¹ := (Rat.one_mul _).symm
      _ = (r * ((n : Rat) + 1)) * ((n : Rat) + 1)⁻¹ := by rw [hmul]
      _ = r * (((n : Rat) + 1) * ((n : Rat) + 1)⁻¹) := Rat.mul_assoc _ _ _
      _ = r * 1 := by rw [Rat.mul_inv_cancel _ hne]
      _ = r := Rat.mul_one _
  rw [h1, Rat.lt_iff]
  simp only [r]
  have hden_lt : (ε.den : Int) < ((n + 1 : Nat) : Int) := by omega
  have hmul_le : (1 : Int) * ((n + 1 : Nat) : Int) ≤ ε.num * ((n + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

/-- Limits of rational sequences are unique. -/
theorem rat_limit_unique {a : Nat → Rat} {L₁ L₂ : Rat}
    (h₁ : TendstoRat a L₁) (h₂ : TendstoRat a L₂) : L₁ = L₂ := by
  by_cases hEq : L₁ = L₂
  · exact hEq
  · exfalso
    have hdiff_ne : L₁ - L₂ ≠ 0 := by grind
    have hdist_pos : 0 < Rat.abs (L₁ - L₂) := by
      unfold Rat.abs
      split <;> grind
    let ε : Rat := Rat.abs (L₁ - L₂) / 2
    have hε : 0 < ε := by grind
    rcases h₁ ε hε with ⟨N₁, hN₁⟩
    rcases h₂ ε hε with ⟨N₂, hN₂⟩
    let N : Nat := max N₁ N₂
    have ha1 : Rat.abs (a N - L₁) < ε := hN₁ N (Nat.le_max_left N₁ N₂)
    have ha2 : Rat.abs (a N - L₂) < ε := hN₂ N (Nat.le_max_right N₁ N₂)
    have htri : Rat.abs (L₁ - L₂) ≤ Rat.abs (L₁ - a N) + Rat.abs (a N - L₂) := by
      have hsplit : L₁ - L₂ = (L₁ - a N) + (a N - L₂) := by grind
      rw [hsplit]
      exact rat_abs_triangle (L₁ - a N) (a N - L₂)
    rw [rat_abs_sub_comm L₁ (a N)] at htri
    grind

/-- Squeeze theorem for rational sequences. -/
theorem rat_limit_squeeze {a b c : Nat → Rat} {L : Rat}
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : TendstoRat a L) (hc : TendstoRat c L) : TendstoRat b L := by
  intro ε hε
  rcases ha ε hε with ⟨N₁, hN₁⟩
  rcases hc ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha_lt : Rat.abs (a n - L) < ε := hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)
  have hc_lt : Rat.abs (c n - L) < ε := hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)
  have hab_n : a n ≤ b n := hab n
  have hbc_n : b n ≤ c n := hbc n
  unfold Rat.abs at ha_lt hc_lt ⊢
  split at ha_lt <;> split at hc_lt <;> split <;> grind

end NoetherSubstrate.AnalysisRat

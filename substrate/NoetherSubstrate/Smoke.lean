import NoetherSubstrate.NumberTheory
import NoetherSubstrate.AnalysisRat
import NoetherSubstrate.AlgebraBasic

namespace NoetherSubstrate.Smoke

open NoetherSubstrate.NumberTheory
open NoetherSubstrate.AnalysisRat
open NoetherSubstrate.AlgebraBasic

/-- Smoke theorem 1: odd square modulo 8 applied to `2 * k + 1`. -/
theorem smoke_nt_odd_sq_mod8 (k : Nat) : ((2 * k + 1) * (2 * k + 1)) % 8 = 1 :=
  odd_sq_mod8 (by omega)

/-- Smoke theorem 2: Fermat recurrence divisibility step for `n = 3`. -/
theorem smoke_nt_fermat_coprime_step (n : Nat) :
    (2 ^ (2 ^ n) + 1) ∣ (2 ^ (2 ^ (n + 1)) - 1) :=
  fermat_step_dvd_next_minus_two n

/-- Smoke theorem 3: triangle inequality over `Rat`. -/
theorem smoke_analysis_triangle (x y : Rat) :
    Rat.abs (x + y) ≤ Rat.abs x + Rat.abs y :=
  rat_abs_triangle x y

/-- Smoke theorem 4: uniqueness of limits for constant rational sequences. -/
theorem smoke_analysis_limit_unique {a : Nat → Rat} {L₁ L₂ : Rat}
    (h₁ : TendstoRat a L₁) (h₂ : TendstoRat a L₂) : L₁ = L₂ :=
  rat_limit_unique h₁ h₂

/-- Smoke theorem 5: socks-and-shoes identity for any group. -/
theorem smoke_algebra_sock_shoe {G : Type u} (Gr : GroupStruct G) (a b : G) :
    Gr.inv (Gr.mul a b) = Gr.mul (Gr.inv b) (Gr.inv a) :=
  group_sock_shoe Gr a b

/-- Smoke theorem 6: Gaussian norm multiplicativity over `Rat`. -/
theorem smoke_algebra_gaussian_norm (a b c d : Rat) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 :=
  gaussian_norm_mul_rat a b c d

#print axioms NoetherSubstrate.Smoke.smoke_nt_odd_sq_mod8
#print axioms NoetherSubstrate.Smoke.smoke_nt_fermat_coprime_step
#print axioms NoetherSubstrate.Smoke.smoke_analysis_triangle
#print axioms NoetherSubstrate.Smoke.smoke_analysis_limit_unique
#print axioms NoetherSubstrate.Smoke.smoke_algebra_sock_shoe
#print axioms NoetherSubstrate.Smoke.smoke_algebra_gaussian_norm

end NoetherSubstrate.Smoke

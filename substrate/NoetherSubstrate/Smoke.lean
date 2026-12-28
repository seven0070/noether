import NoetherSubstrate.NumberTheory
import NoetherSubstrate.AnalysisRat
import NoetherSubstrate.AlgebraBasic
import NoetherSubstrate.SieveAndResidue
import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended

namespace NoetherSubstrate.Smoke

open NoetherSubstrate.NumberTheory
open NoetherSubstrate.AnalysisRat
open NoetherSubstrate.AlgebraBasic
open NoetherSubstrate.SieveAndResidue
open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended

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

/-- Smoke theorem 7: two-step Terras descent on `4 * k + 5`. -/
theorem smoke_sieve_terras_mod4 (k : Nat) :
    terrasStep (terrasStep (4 * k + 5)) < 4 * k + 5 :=
  terras_mod4_eq1_two_step_lt (4 * k + 5) (by omega) (by omega)

/-- Smoke theorem 8: no sum of two squares is congruent to `3` modulo `4`. -/
theorem smoke_sieve_sum_two_sq_mod4 (a b : Nat) :
    (a * a + b * b) % 4 ≠ 3 :=
  sum_two_sq_not_mod4_eq3 a b

/-- Smoke theorem 9: Erdős–Straus residue class `n ≡ 3 (mod 4)`. -/
theorem smoke_sieve_erdos_straus_mod4_eq3 (k : Nat) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = (4 * k + 3) * (y * z + x * z + x * y) :=
  erdos_straus_mod4_eq3_identity k

/-- Smoke theorem 10: Mordell 834/840 Erdős–Straus covering theorem applied to `n = 840 * k + 145`. -/
theorem smoke_mordell_erdos_straus_834 (k : Nat) :
    ErdosStraus (840 * k + 145) :=
  mordell_erdos_straus_834_of_840 (840 * k + 145) (by omega) (by omega)

/-- Smoke theorem 11: Universal Mordell parametric family applied to `p = 11` (`b = 3, d = 3, e = 1`). -/
theorem smoke_mordell_family_p11 (q : Nat) (hq : q ≥ 1) :
    ErdosStraus (11 * q - 3) :=
  erdos_straus_mordell_family 3 3 1 q rfl (by omega) (by omega) hq (by omega)

/-- Smoke theorem 12: Extended Mordell covering theorem mod `4,037,880` applied to `n = 4037880 * k + 121`
(which is exceptional mod `840` but covered via `n ≡ 0 (mod 11)`). -/
theorem smoke_mordell_extended_4037880 (k : Nat) :
    ErdosStraus (4037880 * k + 121) :=
  mordell_extended_covered (4037880 * k + 121) (by omega) (Or.inr (Or.inl (Or.inl (by omega))))

#print axioms NoetherSubstrate.Smoke.smoke_nt_odd_sq_mod8
#print axioms NoetherSubstrate.Smoke.smoke_nt_fermat_coprime_step
#print axioms NoetherSubstrate.Smoke.smoke_analysis_triangle
#print axioms NoetherSubstrate.Smoke.smoke_analysis_limit_unique
#print axioms NoetherSubstrate.Smoke.smoke_algebra_sock_shoe
#print axioms NoetherSubstrate.Smoke.smoke_algebra_gaussian_norm
#print axioms NoetherSubstrate.Smoke.smoke_sieve_terras_mod4
#print axioms NoetherSubstrate.Smoke.smoke_sieve_sum_two_sq_mod4
#print axioms NoetherSubstrate.Smoke.smoke_sieve_erdos_straus_mod4_eq3
#print axioms NoetherSubstrate.Smoke.smoke_mordell_erdos_straus_834
#print axioms NoetherSubstrate.Smoke.smoke_mordell_family_p11
#print axioms NoetherSubstrate.Smoke.smoke_mordell_extended_4037880

end NoetherSubstrate.Smoke

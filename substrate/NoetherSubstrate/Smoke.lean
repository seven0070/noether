import NoetherSubstrate.NumberTheory
import NoetherSubstrate.AnalysisRat
import NoetherSubstrate.AlgebraBasic
import NoetherSubstrate.SieveAndResidue
import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended
import NoetherSubstrate.BealAndOddPerfect
import NoetherSubstrate.PrimeGapAndGoldbach
import NoetherSubstrate.FermatAndMersenne
import NoetherSubstrate.BunyakovskySq1
import NoetherSubstrate.MordellMod1

namespace NoetherSubstrate.Smoke

open NoetherSubstrate.NumberTheory
open NoetherSubstrate.AnalysisRat
open NoetherSubstrate.AlgebraBasic
open NoetherSubstrate.SieveAndResidue
open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended
open NoetherSubstrate.BealAndOddPerfect
open NoetherSubstrate.PrimeGapAndGoldbach
open NoetherSubstrate.FermatAndMersenne
open NoetherSubstrate.BunyakovskySq1
open NoetherSubstrate.MordellMod1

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

/-- Smoke theorem 13: Beal cube-multiple modular obstruction mod `9` for `a^6 + b^9 = c^12`. -/
theorem smoke_beal_cube_multiple_mod9 (a b c : Nat) (h : a ^ 6 + b ^ 9 = c ^ 12) :
    a % 3 = 0 ∨ b % 3 = 0 ∨ c % 3 = 0 :=
  beal_general_cube_multiple_mod9 a b c 2 3 4 (by omega) (by omega) (by omega) h

/-- Smoke theorem 14: Odd perfect Euler mod-4 obstruction for `p = 4 * m + 3` with odd exponent `2 * k + 1`. -/
theorem smoke_odd_perfect_euler_mod4 (m k : Nat) :
    geomSum (4 * m + 3) (2 * k + 1) % 4 = 0 :=
  geomSum_mod4_eq3_odd_exp_div4 (4 * m + 3) k (by omega)

/-- Smoke theorem 15: Brocard's problem last-digit filter for `n ≥ 5`. -/
theorem smoke_brocard_ge5_last_digit (n m : Nat) (hn : n ≥ 5) (h : fact n + 1 = m * m) :
    m % 10 = 1 ∨ m % 10 = 9 :=
  brocard_ge5_last_digit n m hn h

/-- Smoke theorem 16: Twin prime midpoint divisibility by `6` for `p ≥ 5`. -/
theorem smoke_twin_prime_mid_div6 (p : Nat)
    (hp : PrimeGapAndGoldbach.IsPrime p) (hp2 : PrimeGapAndGoldbach.IsPrime (p + 2)) (h5 : p ≥ 5) :
    (p + 1) % 6 = 0 :=
  twin_prime_ge5_mid_div6 p hp hp2 h5

/-- Smoke theorem 17: Goldbach mod-6 classification for prime sums `p + q` (`p, q ≥ 5`). -/
theorem smoke_goldbach_mod6 (p q : Nat)
    (hp : PrimeGapAndGoldbach.IsPrime p) (hq : PrimeGapAndGoldbach.IsPrime q)
    (hp5 : p ≥ 5) (hq5 : q ≥ 5) :
    ((p + q) % 6 = 0 ∧ ((p % 6 = 1 ∧ q % 6 = 5) ∨ (p % 6 = 5 ∧ q % 6 = 1))) ∨
    ((p + q) % 6 = 2 ∧ p % 6 = 1 ∧ q % 6 = 1) ∨
    ((p + q) % 6 = 4 ∧ p % 6 = 5 ∧ q % 6 = 5) :=
  goldbach_mod6_classification p q hp hq hp5 hq5

/-- Smoke theorem 18: Sophie Germain prime mod-6 filter for `p ≥ 5`. -/
theorem smoke_sophie_germain_mod6 (p : Nat)
    (hp : PrimeGapAndGoldbach.IsPrime p) (hsg : PrimeGapAndGoldbach.IsPrime (2 * p + 1))
    (h5 : p ≥ 5) : p % 6 = 5 :=
  sophie_germain_ge5_mod6 p hp hsg h5

/-- Smoke theorem 19: Euler's 1732 factorization of the Fermat number `F_5`. -/
theorem smoke_fermat_5_euler : fermat 5 = 641 * 6700417 :=
  fermat_5_euler_factor

/-- Smoke theorem 20: Fermat numbers `F_n` (`n ≥ 1`) are congruent to `2` modulo `3`. -/
theorem smoke_fermat_mod3 (n : Nat) (hn : n ≥ 1) : fermat n % 3 = 2 :=
  fermat_mod3_eq2 n hn

/-- Smoke theorem 21: Mersenne divisibility `M_a ∣ M_(a * b)`. -/
theorem smoke_mersenne_div_mul (a b : Nat) : mersenne a ∣ mersenne (a * b) :=
  mersenne_div_mul a b

/-- Smoke theorem 22: `n^2 + 1` is never divisible by `3`, `7`, or `11`. -/
theorem smoke_bunya_never_div_3_7_11 (n : Nat) :
    sqPlusOne n % 3 ≠ 0 ∧ sqPlusOne n % 7 ≠ 0 ∧ sqPlusOne n % 11 ≠ 0 :=
  ⟨sq_plus_one_never_div3 n, sq_plus_one_never_div7 n, sq_plus_one_never_div11 n⟩

/-- Smoke theorem 23: exact mod-5 divisibility criterion for `n^2 + 1`. -/
theorem smoke_bunya_mod5_div (n : Nat) :
    sqPlusOne n % 5 = 0 ↔ n % 5 = 2 ∨ n % 5 = 3 :=
  sq_plus_one_mod5_div n

/-- Smoke theorem 24: mod-10 prime filter for `n^2 + 1` with `n ≥ 4`. -/
theorem smoke_bunya_prime_ge17_mod10 (n : Nat) (hn : n ≥ 4)
    (hp : PrimeGapAndGoldbach.IsPrime (sqPlusOne n)) :
    n % 10 = 0 ∨ n % 10 = 4 ∨ n % 10 = 6 :=
  sq_plus_one_prime_ge17_mod10 n hn hp

/-- Smoke theorem 25: `p = 13 ≡ 1 (mod 4)` Mordell family applied to `n = 39 * k + 34`. -/
theorem smoke_mordell_mod1_p13 (k : Nat) :
    ErdosStraus (39 * k + 34) :=
  es_mod13_8 (39 * k + 34) (by omega) (by omega) (by omega)

/-- Smoke theorem 26: `p = 53 ≡ 1 (mod 4)` Mordell family applied to `n = 159 * k + 139`. -/
theorem smoke_mordell_mod1_p53 (k : Nat) :
    ErdosStraus (159 * k + 139) :=
  es_mod53_33 (159 * k + 139) (by omega) (by omega) (by omega)

/-- Smoke theorem 27: `p = 73 ≡ 1 (mod 4)` Mordell family applied to `n = 219 * k + 208`. -/
theorem smoke_mordell_mod1_p73 (k : Nat) :
    ErdosStraus (219 * k + 208) :=
  es_mod73_62 (219 * k + 208) (by omega) (by omega) (by omega)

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
#print axioms NoetherSubstrate.Smoke.smoke_beal_cube_multiple_mod9
#print axioms NoetherSubstrate.Smoke.smoke_odd_perfect_euler_mod4
#print axioms NoetherSubstrate.Smoke.smoke_brocard_ge5_last_digit
#print axioms NoetherSubstrate.Smoke.smoke_twin_prime_mid_div6
#print axioms NoetherSubstrate.Smoke.smoke_goldbach_mod6
#print axioms NoetherSubstrate.Smoke.smoke_sophie_germain_mod6
#print axioms NoetherSubstrate.Smoke.smoke_fermat_5_euler
#print axioms NoetherSubstrate.Smoke.smoke_fermat_mod3
#print axioms NoetherSubstrate.Smoke.smoke_mersenne_div_mul
#print axioms NoetherSubstrate.Smoke.smoke_bunya_never_div_3_7_11
#print axioms NoetherSubstrate.Smoke.smoke_bunya_mod5_div
#print axioms NoetherSubstrate.Smoke.smoke_bunya_prime_ge17_mod10
#print axioms NoetherSubstrate.Smoke.smoke_mordell_mod1_p13
#print axioms NoetherSubstrate.Smoke.smoke_mordell_mod1_p53
#print axioms NoetherSubstrate.Smoke.smoke_mordell_mod1_p73

end NoetherSubstrate.Smoke

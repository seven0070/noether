import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended

namespace NoetherSubstrate.MordellMod1

open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended

/-!
# Universal $p \equiv 1 \pmod 4$ Mordell Family for the Erdős–Straus Conjecture

For any integer `p` with `3 * p + 1 = 4 * B` (in particular, any prime `p ≡ 1 (mod 4)`
with `p ≠ 3`, so `p % 3 ∈ {1, 2}`), every factorization `B = d * e` with `d ≡ 2 (mod 3)`
covers the infinite residue class `n ≡ -d (mod p)` intersected with `n ≡ 1 (mod 3)`
(which includes all 6 Mordell exceptional classes modulo `840`).

Note: The full Erdős–Straus conjecture remains `OPEN_UNSOLVED`.
-/

/-- Universal $p \equiv 1 \pmod 4$ Mordell parametric theorem:
if `3 * p + 1 = 4 * B` with `p % 3 ∈ {1, 2}`, `B = d * e` (`d, e ≥ 1`), `d % 3 = 2`,
`n % 3 = 1`, `(n + d) % p = 0`, and `n ≥ 2`, then `n + d = (4 * B - 1) * q` for some
`q ≥ 1`, so `erdos_straus_mordell_family` yields `ErdosStraus n`. -/
theorem erdos_straus_mordell_mod1_family (p B d e n : Nat)
    (hp : 3 * p + 1 = 4 * B) (hp3 : p % 3 = 1 ∨ p % 3 = 2)
    (hB : B = d * e) (hd : d ≥ 1) (he : e ≥ 1)
    (hd3 : d % 3 = 2) (hn3 : n % 3 = 1) (hnp : (n + d) % p = 0)
    (hn : n ≥ 2) :
    ErdosStraus n := by
  let k := (n + d) / p
  have hpk_eq : n + d = p * k := by
    have hdiv := Nat.div_add_mod (n + d) p
    rw [hnp, Nat.add_zero] at hdiv
    exact hdiv.symm
  have hpk3 : (p * k) % 3 = 0 := by
    have hnd3 : (n + d) % 3 = 0 := by omega
    rw [← hpk_eq]
    exact hnd3
  have hk3 : k % 3 = 0 := by
    rw [Nat.mul_mod] at hpk3
    rcases hp3 with hp1 | hp2
    · rw [hp1] at hpk3
      omega
    · rw [hp2] at hpk3
      omega
  let q := k / 3
  have hk_eq : k = 3 * q := by omega
  have hnd_eq : n + d = (4 * B - 1) * q := by
    have h3p : 3 * p = 4 * B - 1 := by omega
    calc n + d = p * k := hpk_eq
      _ = p * (3 * q) := by rw [hk_eq]
      _ = (3 * p) * q := by rw [← Nat.mul_assoc, Nat.mul_comm p 3]
      _ = (4 * B - 1) * q := by rw [h3p]
  have hge : (4 * B - 1) * q ≥ d + 1 := by omega
  have hq : q ≥ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hge
      omega
    · omega
  have hn_eq : n = (4 * B - 1) * q - d := by omega
  rw [hn_eq]
  exact erdos_straus_mordell_family B d e q hB hd he hq hge

/-! ### Prime family `p = 13` (`3 * 13 + 1 = 4 * 10`, `B = 10`) -/

/-- Covering lemma for `n ≡ 0 (mod 13)` (`n ≥ 2`): `4 / 13 = 1 / 4 + 1 / 26 + 1 / 52`. -/
theorem es_mod13_0 (n : Nat) (hn : n ≥ 2) (h : n % 13 = 0) : ErdosStraus n := by
  have h13 : ErdosStraus 13 := ⟨4, 26, 52, by omega, by omega, by omega, by decide⟩
  have heq : n = 13 * (n / 13) := by omega
  rw [heq]
  exact erdos_straus_mul 13 (n / 13) (by omega) h13

/-- Covering lemma for `n ≡ 8 (mod 13)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (10, 5, 2)`. -/
theorem es_mod13_8 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 13 = 8) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 13 10 5 2 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 11 (mod 13)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (10, 2, 5)`. -/
theorem es_mod13_11 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 13 = 11) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 13 10 2 5 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-! ### Prime family `p = 29` (`3 * 29 + 1 = 4 * 22`, `B = 22`) -/

/-- Covering lemma for `n ≡ 0 (mod 29)` (`n ≥ 2`): `4 / 29 = 1 / 8 + 1 / 116 + 1 / 232`. -/
theorem es_mod29_0 (n : Nat) (hn : n ≥ 2) (h : n % 29 = 0) : ErdosStraus n := by
  have h29 : ErdosStraus 29 := ⟨8, 116, 232, by omega, by omega, by omega, by decide⟩
  have heq : n = 29 * (n / 29) := by omega
  rw [heq]
  exact erdos_straus_mul 29 (n / 29) (by omega) h29

/-- Covering lemma for `n ≡ 18 (mod 29)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (22, 11, 2)`. -/
theorem es_mod29_18 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 29 = 18) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 29 22 11 2 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 27 (mod 29)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (22, 2, 11)`. -/
theorem es_mod29_27 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 29 = 27) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 29 22 2 11 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-! ### Prime family `p = 37` (`3 * 37 + 1 = 4 * 28`, `B = 28`) -/

/-- Covering lemma for `n ≡ 0 (mod 37)` (`n ≥ 2`): `4 / 37 = 1 / 10 + 1 / 185 + 1 / 370`. -/
theorem es_mod37_0 (n : Nat) (hn : n ≥ 2) (h : n % 37 = 0) : ErdosStraus n := by
  have h37 : ErdosStraus 37 := ⟨10, 185, 370, by omega, by omega, by omega, by decide⟩
  have heq : n = 37 * (n / 37) := by omega
  rw [heq]
  exact erdos_straus_mul 37 (n / 37) (by omega) h37

/-- Covering lemma for `n ≡ 23 (mod 37)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (28, 14, 2)`. -/
theorem es_mod37_23 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 37 = 23) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 37 28 14 2 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 35 (mod 37)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (28, 2, 14)`. -/
theorem es_mod37_35 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 37 = 35) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 37 28 2 14 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-! ### Prime family `p = 53` (`3 * 53 + 1 = 4 * 40`, `B = 40`) -/

/-- Covering lemma for `n ≡ 0 (mod 53)` (`n ≥ 2`): `4 / 53 = 1 / 14 + 1 / 371 + 1 / 742`. -/
theorem es_mod53_0 (n : Nat) (hn : n ≥ 2) (h : n % 53 = 0) : ErdosStraus n := by
  have h53 : ErdosStraus 53 := ⟨14, 371, 742, by omega, by omega, by omega, by decide⟩
  have heq : n = 53 * (n / 53) := by omega
  rw [heq]
  exact erdos_straus_mul 53 (n / 53) (by omega) h53

/-- Covering lemma for `n ≡ 33 (mod 53)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (40, 20, 2)`. -/
theorem es_mod53_33 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 53 = 33) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 53 40 20 2 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 45 (mod 53)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (40, 8, 5)`. -/
theorem es_mod53_45 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 53 = 45) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 53 40 8 5 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 48 (mod 53)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (40, 5, 8)`. -/
theorem es_mod53_48 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 53 = 48) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 53 40 5 8 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 51 (mod 53)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (40, 2, 20)`. -/
theorem es_mod53_51 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 53 = 51) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 53 40 2 20 n rfl (Or.inr rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-! ### Prime family `p = 61` (`3 * 61 + 1 = 4 * 46`, `B = 46`) -/

/-- Covering lemma for `n ≡ 0 (mod 61)` (`n ≥ 2`): `4 / 61 = 1 / 16 + 1 / 488 + 1 / 976`. -/
theorem es_mod61_0 (n : Nat) (hn : n ≥ 2) (h : n % 61 = 0) : ErdosStraus n := by
  have h61 : ErdosStraus 61 := ⟨16, 488, 976, by omega, by omega, by omega, by decide⟩
  have heq : n = 61 * (n / 61) := by omega
  rw [heq]
  exact erdos_straus_mul 61 (n / 61) (by omega) h61

/-- Covering lemma for `n ≡ 38 (mod 61)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (46, 23, 2)`. -/
theorem es_mod61_38 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 61 = 38) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 61 46 23 2 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 59 (mod 61)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (46, 2, 23)`. -/
theorem es_mod61_59 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 61 = 59) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 61 46 2 23 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-! ### Prime family `p = 73` (`3 * 73 + 1 = 4 * 55`, `B = 55`) -/

/-- Covering lemma for `n ≡ 0 (mod 73)` (`n ≥ 2`): `4 / 73 = 1 / 20 + 1 / 292 + 1 / 730`. -/
theorem es_mod73_0 (n : Nat) (hn : n ≥ 2) (h : n % 73 = 0) : ErdosStraus n := by
  have h73 : ErdosStraus 73 := ⟨20, 292, 730, by omega, by omega, by omega, by decide⟩
  have heq : n = 73 * (n / 73) := by omega
  rw [heq]
  exact erdos_straus_mul 73 (n / 73) (by omega) h73

/-- Covering lemma for `n ≡ 62 (mod 73)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (55, 11, 5)`. -/
theorem es_mod73_62 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 73 = 62) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 73 55 11 5 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

/-- Covering lemma for `n ≡ 68 (mod 73)` with `n ≡ 1 (mod 3)`, via `(B, d, e) = (55, 5, 11)`. -/
theorem es_mod73_68 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 73 = 68) :
    ErdosStraus n :=
  erdos_straus_mordell_mod1_family 73 55 5 11 n rfl (Or.inl rfl) rfl
    (by omega) (by omega) rfl hn3 (by omega) hn

end NoetherSubstrate.MordellMod1

import NoetherSubstrate.MordellErdosStraus

namespace NoetherSubstrate.MordellExtended

open NoetherSubstrate.MordellErdosStraus

/-- Scaling lemma (right-multiplication form): if `p` satisfies the Erdős–Straus
equation, then so does any positive multiple `p * k`. -/
theorem erdos_straus_mul (p k : Nat) (hk : k ≥ 1) (hp : ErdosStraus p) :
    ErdosStraus (p * k) := by
  rw [Nat.mul_comm]
  exact es_mul hp hk

/-- Universal Mordell parametric family theorem:
for any factorization `b = d * e` with `d, e, q ≥ 1` and `n = (4 * b - 1) * q - d ≥ 1`,
we have `n + q + d = 4 * b * q`, giving the explicit Erdős–Straus decomposition
`4 / n = 1 / (b * q) + 1 / (b * n) + 1 / (e * q * n)`.

Every prime of the form `p = 4 * b - 1` generates one infinite residue-class family
`n ≡ -d (mod p)` for each positive divisor `d ∣ b`. -/
theorem erdos_straus_mordell_family (b d e q : Nat)
    (hb : b = d * e) (hd : d ≥ 1) (he : e ≥ 1) (hq : q ≥ 1)
    (hn : (4 * b - 1) * q ≥ d + 1) :
    ErdosStraus ((4 * b - 1) * q - d) := by
  have hb_pos : b ≥ 1 := by
    rw [hb]
    exact Nat.mul_pos hd he
  let n := (4 * b - 1) * q - d
  have hn_pos : n ≥ 1 := by omega
  have hsum : n + q + d = 4 * b * q := by
    have h4b : 4 * b - 1 + 1 = 4 * b := by omega
    have hmul : (4 * b - 1) * q + q = 4 * b * q := by
      calc (4 * b - 1) * q + q
          = (4 * b - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        _ = 4 * b * q := by rw [h4b]
    omega
  refine ⟨b * q, b * n, e * q * n,
    Nat.mul_pos hb_pos hq,
    Nat.mul_pos hb_pos hn_pos,
    Nat.mul_pos (Nat.mul_pos he hq) hn_pos, ?_⟩
  rw [hb] at hsum ⊢
  grind

/-- Helper deriving `ErdosStraus n` for `n ≡ p - d (mod p)` where `p = 4 * b - 1`
and `b = d * e`, from `erdos_straus_mordell_family`. -/
private theorem es_mordell_residue (b d e p n : Nat)
    (hb : b = d * e) (hd : d ≥ 1) (he : e ≥ 1)
    (hp : p = 4 * b - 1) (hd_lt : d < p)
    (_hn : n ≥ p - d) (hmod : n % p = p - d) :
    ErdosStraus n := by
  let q := n / p + 1
  have hq : q ≥ 1 := Nat.succ_pos (n / p)
  have hnp : p * q ≥ d + 1 := by
    have hle : p ≤ p * q := Nat.le_mul_of_pos_right p hq
    omega
  have heq : n = p * q - d := by
    have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have hmul : p * q = p * (n / p) + p := by
      dsimp only [q]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, hp]
  exact erdos_straus_mordell_family b d e q hb hd he hq (by rw [← hp]; exact hnp)

/-! ### Prime family `p = 11 = 4 * 3 - 1` (`b = 3`) -/

/-- Covering lemma for `n ≡ 0 (mod 11)` (`n ≥ 11`): `4 / 11 = 1 / 4 + 1 / 11 + 1 / 44`. -/
theorem es_mod11_0 (n : Nat) (hn : n ≥ 11) (h : n % 11 = 0) : ErdosStraus n := by
  have h11 : ErdosStraus 11 := ⟨4, 11, 44, by omega, by omega, by omega, by decide⟩
  have heq : n = 11 * (n / 11) := by omega
  rw [heq]
  exact erdos_straus_mul 11 (n / 11) (by omega) h11

/-- Covering lemma for `n ≡ 8 (mod 11)` (`n ≥ 8`), via `(b, d, e) = (3, 3, 1)`. -/
theorem es_mod11_8 (n : Nat) (hn : n ≥ 8) (h : n % 11 = 8) : ErdosStraus n :=
  es_mordell_residue 3 3 1 11 n rfl (by omega) (by omega) rfl (by omega) hn h

/-- Covering lemma for `n ≡ 10 (mod 11)` (`n ≥ 10`), via `(b, d, e) = (3, 1, 3)`. -/
theorem es_mod11_10 (n : Nat) (hn : n ≥ 10) (h : n % 11 = 10) : ErdosStraus n :=
  es_mordell_residue 3 1 3 11 n rfl (by omega) (by omega) rfl (by omega) hn h

/-! ### Prime family `p = 19 = 4 * 5 - 1` (`b = 5`) -/

/-- Covering lemma for `n ≡ 0 (mod 19)` (`n ≥ 19`): `4 / 19 = 1 / 5 + 1 / 100 + 1 / 1900`. -/
theorem es_mod19_0 (n : Nat) (hn : n ≥ 19) (h : n % 19 = 0) : ErdosStraus n := by
  have h19 : ErdosStraus 19 := ⟨5, 100, 1900, by omega, by omega, by omega, by decide⟩
  have heq : n = 19 * (n / 19) := by omega
  rw [heq]
  exact erdos_straus_mul 19 (n / 19) (by omega) h19

/-- Covering lemma for `n ≡ 14 (mod 19)` (`n ≥ 14`), via `(b, d, e) = (5, 5, 1)`. -/
theorem es_mod19_14 (n : Nat) (hn : n ≥ 14) (h : n % 19 = 14) : ErdosStraus n :=
  es_mordell_residue 5 5 1 19 n rfl (by omega) (by omega) rfl (by omega) hn h

/-- Covering lemma for `n ≡ 18 (mod 19)` (`n ≥ 18`), via `(b, d, e) = (5, 1, 5)`. -/
theorem es_mod19_18 (n : Nat) (hn : n ≥ 18) (h : n % 19 = 18) : ErdosStraus n :=
  es_mordell_residue 5 1 5 19 n rfl (by omega) (by omega) rfl (by omega) hn h

/-! ### Prime family `p = 23 = 4 * 6 - 1` (`b = 6`) -/

/-- Covering lemma for `n ≡ 0 (mod 23)` (`n ≥ 23`): `4 / 23 = 1 / 6 + 1 / 276 + 1 / 276`. -/
theorem es_mod23_0 (n : Nat) (hn : n ≥ 23) (h : n % 23 = 0) : ErdosStraus n := by
  have h23 : ErdosStraus 23 := ⟨6, 276, 276, by omega, by omega, by omega, by decide⟩
  have heq : n = 23 * (n / 23) := by omega
  rw [heq]
  exact erdos_straus_mul 23 (n / 23) (by omega) h23

/-- Covering lemma for `n ≡ 17 (mod 23)` (`n ≥ 17`), via `(b, d, e) = (6, 6, 1)`. -/
theorem es_mod23_17 (n : Nat) (hn : n ≥ 17) (h : n % 23 = 17) : ErdosStraus n :=
  es_mordell_residue 6 6 1 23 n rfl (by omega) (by omega) rfl (by omega) hn h

/-- Covering lemma for `n ≡ 20 (mod 23)` (`n ≥ 20`), via `(b, d, e) = (6, 3, 2)`. -/
theorem es_mod23_20 (n : Nat) (hn : n ≥ 20) (h : n % 23 = 20) : ErdosStraus n :=
  es_mordell_residue 6 3 2 23 n rfl (by omega) (by omega) rfl (by omega) hn h

/-- Covering lemma for `n ≡ 21 (mod 23)` (`n ≥ 21`), via `(b, d, e) = (6, 2, 3)`. -/
theorem es_mod23_21 (n : Nat) (hn : n ≥ 21) (h : n % 23 = 21) : ErdosStraus n :=
  es_mordell_residue 6 2 3 23 n rfl (by omega) (by omega) rfl (by omega) hn h

/-- Covering lemma for `n ≡ 22 (mod 23)` (`n ≥ 22`), via `(b, d, e) = (6, 1, 6)`. -/
theorem es_mod23_22 (n : Nat) (hn : n ≥ 22) (h : n % 23 = 22) : ErdosStraus n :=
  es_mordell_residue 6 1 6 23 n rfl (by omega) (by omega) rfl (by omega) hn h

/-! ### Flagship Combined Theorem -/

/-- Exact residue-class count modulo `4,037,880 = 840 * 11 * 19 * 23`:
`4,037,880 - 6 * 8 * 16 * 18 = 4,024,056` covered classes (`99.6576%`). -/
theorem mordell_extended_density_count :
    4037880 - 6 * 8 * 16 * 18 = 4024056 := by decide

/-- Extended Mordell covering theorem modulo `4,037,880 = 840 * 11 * 19 * 23`:
every `n ≥ 2` outside the 6 Mordell exceptional classes mod `840` OR lying in any
of the proved `mod 11`, `mod 19`, or `mod 23` Mordell family classes satisfies
the Erdős–Straus conjecture (`4,024,056 / 4,037,880` residue classes covered).

The full Erdős–Straus conjecture remains `OPEN_UNSOLVED` because `13,824`
residue classes modulo `4,037,880` remain uncovered. -/
theorem mordell_extended_covered (n : Nat) (hn : n ≥ 2)
    (hcov :
      (n % 840 ≠ 1 ∧ n % 840 ≠ 121 ∧ n % 840 ≠ 169 ∧
       n % 840 ≠ 289 ∧ n % 840 ≠ 361 ∧ n % 840 ≠ 529) ∨
      (n % 11 = 0 ∨ n % 11 = 8 ∨ n % 11 = 10) ∨
      (n % 19 = 0 ∨ n % 19 = 14 ∨ n % 19 = 18) ∨
      (n % 23 = 0 ∨ n % 23 = 17 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22)) :
    ErdosStraus n := by
  rcases hcov with h840 | h11 | h19 | h23
  · exact mordell_erdos_straus_834_of_840 n hn h840
  · rcases h11 with h0 | h8 | h10
    · exact es_mod11_0 n (by omega) h0
    · exact es_mod11_8 n (by omega) h8
    · exact es_mod11_10 n (by omega) h10
  · rcases h19 with h0 | h14 | h18
    · exact es_mod19_0 n (by omega) h0
    · exact es_mod19_14 n (by omega) h14
    · exact es_mod19_18 n (by omega) h18
  · rcases h23 with h0 | h17 | h20 | h21 | h22
    · exact es_mod23_0 n (by omega) h0
    · exact es_mod23_17 n (by omega) h17
    · exact es_mod23_20 n (by omega) h20
    · exact es_mod23_21 n (by omega) h21
    · exact es_mod23_22 n (by omega) h22

end NoetherSubstrate.MordellExtended

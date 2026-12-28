namespace NoetherSubstrate.MordellErdosStraus

/-- Cleared-denominator Erdős–Straus predicate: `4 / n = 1 / x + 1 / y + 1 / z`
with positive natural denominators `x, y, z ≥ 1`. -/
def ErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-- Scaling lemma: if `d` satisfies the Erdős–Straus equation, then so does any
positive multiple `k * d`. -/
theorem es_mul {d k : Nat} (hd : ErdosStraus d) (hk : k ≥ 1) : ErdosStraus (k * d) := by
  rcases hd with ⟨x, y, z, hx, hy, hz, h⟩
  refine ⟨k * x, k * y, k * z,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 0 (mod 2)` (`n ≥ 2`): `4 / 2 = 1 / 1 + 1 / 2 + 1 / 2`. -/
theorem es_mod2_0 (n : Nat) (hn : n ≥ 2) (h : n % 2 = 0) : ErdosStraus n := by
  have h2 : ErdosStraus 2 := ⟨1, 2, 2, by omega, by omega, by omega, by decide⟩
  have heq : n = (n / 2) * 2 := by omega
  rw [heq]
  exact es_mul h2 (by omega)

/-- Covering lemma for `n ≡ 0 (mod 3)` (`n ≥ 2`): `4 / 3 = 1 / 1 + 1 / 4 + 1 / 12`. -/
theorem es_mod3_0 (n : Nat) (hn : n ≥ 2) (h : n % 3 = 0) : ErdosStraus n := by
  have h3 : ErdosStraus 3 := ⟨1, 4, 12, by omega, by omega, by omega, by decide⟩
  have heq : n = (n / 3) * 3 := by omega
  rw [heq]
  exact es_mul h3 (by omega)

/-- Covering lemma for `n ≡ 2 (mod 3)`:
`4 / (3k + 2) = 1 / (k + 1) + 1 / (3k + 2) + 1 / ((k + 1)(3k + 2))`. -/
theorem es_mod3_2 (n : Nat) (h : n % 3 = 2) : ErdosStraus n := by
  let k := n / 3
  have hk : n = 3 * k + 2 := by omega
  rw [hk]
  refine ⟨k + 1, 3 * k + 2, (k + 1) * (3 * k + 2), by omega, by omega,
    Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 3 (mod 4)`:
`4 / (4k + 3) = 1 / (k + 1) + 1 / (2(k + 1)(4k + 3)) + 1 / (2(k + 1)(4k + 3))`. -/
theorem es_mod4_3 (n : Nat) (h : n % 4 = 3) : ErdosStraus n := by
  let k := n / 4
  have hk : n = 4 * k + 3 := by omega
  rw [hk]
  let m := 2 * (k + 1) * (4 * k + 3)
  have hm : m ≥ 1 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨k + 1, m, m, by omega, hm, hm, ?_⟩
  dsimp only [m]
  grind

/-- Covering lemma for `n ≡ 5 (mod 8)`:
`4 / (8k + 5) = 1 / (2k + 2) + 1 / ((k + 1)(8k + 5)) + 1 / (2(k + 1)(8k + 5))`. -/
theorem es_mod8_5 (n : Nat) (h : n % 8 = 5) : ErdosStraus n := by
  let k := n / 8
  have hk : n = 8 * k + 5 := by omega
  rw [hk]
  refine ⟨2 * k + 2, (k + 1) * (8 * k + 5), 2 * (k + 1) * (8 * k + 5),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 0 (mod 5)` (`n ≥ 2`): `4 / 5 = 1 / 2 + 1 / 4 + 1 / 20`. -/
theorem es_mod5_0 (n : Nat) (hn : n ≥ 2) (h : n % 5 = 0) : ErdosStraus n := by
  have h5 : ErdosStraus 5 := ⟨2, 4, 20, by omega, by omega, by omega, by decide⟩
  have heq : n = (n / 5) * 5 := by omega
  rw [heq]
  exact es_mul h5 (by omega)

/-- Covering lemma for `n ≡ 17 (mod 20)` (covers `n ≡ 1 (mod 24), n ≡ 2 (mod 5)`):
`4 / (20k + 17) = 1 / (5(k + 1)) + 1 / (2(k + 1)(20k + 17)) + 1 / (10(k + 1)(20k + 17))`. -/
theorem es_mod20_17 (n : Nat) (h : n % 20 = 17) : ErdosStraus n := by
  let k := n / 20
  have hk : n = 20 * k + 17 := by omega
  rw [hk]
  refine ⟨5 * (k + 1), 2 * (k + 1) * (20 * k + 17), 10 * (k + 1) * (20 * k + 17),
    by omega,
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 33 (mod 40)` (covers `n ≡ 1 (mod 24), n ≡ 3 (mod 5)`):
`4 / (40k + 33) = 1 / (10(k + 1)) + 1 / (2(k + 1)(40k + 33)) + 1 / (5(k + 1)(40k + 33))`. -/
theorem es_mod40_33 (n : Nat) (h : n % 40 = 33) : ErdosStraus n := by
  let k := n / 40
  have hk : n = 40 * k + 33 := by omega
  rw [hk]
  refine ⟨10 * (k + 1), 2 * (k + 1) * (40 * k + 33), 5 * (k + 1) * (40 * k + 33),
    by omega,
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 0 (mod 7)` (`n ≥ 2`): `4 / 7 = 1 / 2 + 1 / 15 + 1 / 210`. -/
theorem es_mod7_0 (n : Nat) (hn : n ≥ 2) (h : n % 7 = 0) : ErdosStraus n := by
  have h7 : ErdosStraus 7 := ⟨2, 15, 210, by omega, by omega, by omega, by decide⟩
  have heq : n = (n / 7) * 7 := by omega
  rw [heq]
  exact es_mul h7 (by omega)

/-- Covering lemma for `n ≡ 73 (mod 84)` (covers `n ≡ 1 (mod 24), n ≡ 3 (mod 7)`):
`4 / (84k + 73) = 1 / (21(k + 1)) + 1 / (2(k + 1)(84k + 73)) + 1 / (42(k + 1)(84k + 73))`. -/
theorem es_mod84_73 (n : Nat) (h : n % 84 = 73) : ErdosStraus n := by
  let k := n / 84
  have hk : n = 84 * k + 73 := by omega
  rw [hk]
  refine ⟨21 * (k + 1), 2 * (k + 1) * (84 * k + 73), 42 * (k + 1) * (84 * k + 73),
    by omega,
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 41 (mod 56)` (covers `n ≡ 1 (mod 24), n ≡ 6 (mod 7)`):
`4 / (56k + 41) = 1 / (14(k + 1)) + 1 / ((k + 1)(56k + 41)) + 1 / (14(k + 1)(56k + 41))`. -/
theorem es_mod56_41 (n : Nat) (h : n % 56 = 41) : ErdosStraus n := by
  let k := n / 56
  have hk : n = 56 * k + 41 := by omega
  rw [hk]
  refine ⟨14 * (k + 1), (k + 1) * (56 * k + 41), 14 * (k + 1) * (56 * k + 41),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- Covering lemma for `n ≡ 145 (mod 168)` (covers `n ≡ 1 (mod 24), n ≡ 5 (mod 7)`):
`4 / (168k + 145) = 1 / (42(k + 1)) + 1 / (2(k + 1)(168k + 145)) + 1 / (21(k + 1)(168k + 145))`. -/
theorem es_mod168_145 (n : Nat) (h : n % 168 = 145) : ErdosStraus n := by
  let k := n / 168
  have hk : n = 168 * k + 145 := by omega
  rw [hk]
  refine ⟨42 * (k + 1), 2 * (k + 1) * (168 * k + 145), 21 * (k + 1) * (168 * k + 145),
    by omega,
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  grind

/-- CRT helper: `n ≡ 1 (mod 24)`, `n % 5 ∈ {1, 4}`, and `n % 7 ∈ {1, 2, 4}`
forces `n % 840 ∈ {1, 121, 169, 289, 361, 529}`. -/
private theorem crt_840_exceptional (n : Nat)
    (h24 : n % 24 = 1)
    (h5 : n % 5 = 1 ∨ n % 5 = 4)
    (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :
    n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨
      n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529 := by
  rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> omega

/-- Mordell's Theorem (1967): the Erdős–Straus conjecture holds for all `n ≥ 2`
except possibly the 6 quadratic-residue classes modulo `840`:
`n % 840 ∈ {1, 121, 169, 289, 361, 529}` (834 of 840 classes covered). -/
theorem mordell_erdos_straus_834_of_840 (n : Nat) (hn : n ≥ 2)
    (hres : n % 840 ≠ 1 ∧ n % 840 ≠ 121 ∧ n % 840 ≠ 169 ∧
            n % 840 ≠ 289 ∧ n % 840 ≠ 361 ∧ n % 840 ≠ 529) :
    ErdosStraus n := by
  by_cases h2 : n % 2 = 0
  · exact es_mod2_0 n hn h2
  by_cases h3_0 : n % 3 = 0
  · exact es_mod3_0 n hn h3_0
  by_cases h3_2 : n % 3 = 2
  · exact es_mod3_2 n h3_2
  by_cases h4_3 : n % 4 = 3
  · exact es_mod4_3 n h4_3
  by_cases h8_5 : n % 8 = 5
  · exact es_mod8_5 n h8_5
  have h24 : n % 24 = 1 := by omega
  clear h2 h3_0 h3_2 h4_3 h8_5
  by_cases h5_0 : n % 5 = 0
  · exact es_mod5_0 n hn h5_0
  by_cases h5_2 : n % 5 = 2
  · exact es_mod20_17 n (by omega)
  by_cases h5_3 : n % 5 = 3
  · exact es_mod40_33 n (by omega)
  have h5 : n % 5 = 1 ∨ n % 5 = 4 := by omega
  clear h5_0 h5_2 h5_3
  by_cases h7_0 : n % 7 = 0
  · exact es_mod7_0 n hn h7_0
  by_cases h7_3 : n % 7 = 3
  · exact es_mod84_73 n (by omega)
  by_cases h7_6 : n % 7 = 6
  · exact es_mod56_41 n (by omega)
  by_cases h7_5 : n % 7 = 5
  · exact es_mod168_145 n (by omega)
  have h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
  have h840 := crt_840_exceptional n h24 h5 h7
  rcases h840 with h | h | h | h | h | h <;>
    simp [h] at hres

end NoetherSubstrate.MordellErdosStraus

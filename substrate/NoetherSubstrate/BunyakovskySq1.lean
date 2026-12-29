import NoetherSubstrate.PrimeGapAndGoldbach

/-!
# Bunyakovsky / Landau's 4th Problem (`n^2 + 1` Primes) — Modular Obstructions

Pure core Lean 4.37.1 modular obstructions and residue filters for the classic
open conjecture of Bunyakovsky (1857) / Landau's 4th Problem (1912), which asks
whether infinitely many primes have the form `n^2 + 1`:

1. **Quadratic Non-Residue Obstructions (`-1` not a square mod `p` for `p ≡ 3 (mod 4)`):**
   `n^2 + 1` is never divisible by `3`, `4`, `7`, or `11`.
2. **Splitting Prime Divisibility (`p ≡ 1 (mod 4)`):**
   Exact iff criteria for `5 ∣ (n^2 + 1)` (`n ≡ 2, 3 (mod 5)`) and
   `13 ∣ (n^2 + 1)` (`n ≡ 5, 8 (mod 13)`).
3. **Parity & Mod-4 / Mod-10 Prime Filters:**
   For `n ≥ 2`, primality of `n^2 + 1` forces `n` to be even (`n^2 + 1 ≡ 1 (mod 4)`).
   For `n ≥ 4`, primality of `n^2 + 1` forces `n % 10 ∈ {0, 4, 6}`, eliminating
   70% of all natural numbers `n ≥ 4`.

Bunyakovsky's Conjecture and Landau's 4th Problem (`n^2 + 1` primes) remain
`OPEN_UNSOLVED`; this module provides machine-checked modular and parity
structural lemmas with zero Mathlib and zero custom axioms.
-/

namespace NoetherSubstrate.BunyakovskySq1

open NoetherSubstrate.PrimeGapAndGoldbach

/-- The Bunyakovsky / Landau polynomial `n^2 + 1` on `Nat`. -/
def sqPlusOne (n : Nat) : Nat := n * n + 1

private theorem sqPlusOne_mod (n m : Nat) :
    sqPlusOne n % m = ((n % m) * (n % m) + 1) % m := by
  unfold sqPlusOne
  rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]

/-! ## 1. Universal Non-Divisibility Obstructions (`OPEN_UNSOLVED`) -/

/-- `n^2 + 1` is never divisible by `3` (`-1` is a quadratic non-residue mod `3`). -/
theorem sq_plus_one_never_div3 (n : Nat) : sqPlusOne n % 3 ≠ 0 := by
  rw [sqPlusOne_mod]
  have hr : n % 3 < 3 := Nat.mod_lt n (by omega)
  match n % 3, hr with
  | 0, _ | 1, _ | 2, _ => decide

/-- `n^2 + 1` is never divisible by `4`. -/
theorem sq_plus_one_never_div4 (n : Nat) : sqPlusOne n % 4 ≠ 0 := by
  rw [sqPlusOne_mod]
  have hr : n % 4 < 4 := Nat.mod_lt n (by omega)
  match n % 4, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

/-- `n^2 + 1` is never divisible by `7` (`-1` is a quadratic non-residue mod `7`). -/
theorem sq_plus_one_never_div7 (n : Nat) : sqPlusOne n % 7 ≠ 0 := by
  rw [sqPlusOne_mod]
  have hr : n % 7 < 7 := Nat.mod_lt n (by omega)
  match n % 7, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide

/-- `n^2 + 1` is never divisible by `11` (`-1` is a quadratic non-residue mod `11`). -/
theorem sq_plus_one_never_div11 (n : Nat) : sqPlusOne n % 11 ≠ 0 := by
  rw [sqPlusOne_mod]
  have hr : n % 11 < 11 := Nat.mod_lt n (by omega)
  match n % 11, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide

/-! ## 2. Exact Splitting-Prime Divisibility Criteria (`OPEN_UNSOLVED`) -/

/-- `5 ∣ (n^2 + 1)` if and only if `n ≡ 2` or `3 (mod 5)`. -/
theorem sq_plus_one_mod5_div (n : Nat) :
    sqPlusOne n % 5 = 0 ↔ n % 5 = 2 ∨ n % 5 = 3 := by
  rw [sqPlusOne_mod]
  have hr : n % 5 < 5 := Nat.mod_lt n (by omega)
  match n % 5, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

/-- `13 ∣ (n^2 + 1)` if and only if `n ≡ 5` or `8 (mod 13)`. -/
theorem sq_plus_one_mod13_div (n : Nat) :
    sqPlusOne n % 13 = 0 ↔ n % 13 = 5 ∨ n % 13 = 8 := by
  rw [sqPlusOne_mod]
  have hr : n % 13 < 13 := Nat.mod_lt n (by omega)
  match n % 13, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => decide

/-! ## 3. Parity, Mod-4, and Mod-10 Prime Filters (`OPEN_UNSOLVED`) -/

/-- When `n` is even, `n^2 + 1 ≡ 1 (mod 4)`. -/
theorem sq_plus_one_even_mod4_eq1 (n : Nat) (he : n % 2 = 0) :
    sqPlusOne n % 4 = 1 := by
  rw [sqPlusOne_mod]
  have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h4 with h | h <;> rw [h] <;> decide

/-- When `n` is odd, `n^2 + 1` is even. -/
theorem sq_plus_one_odd_div2 (n : Nat) (ho : n % 2 = 1) :
    sqPlusOne n % 2 = 0 := by
  rw [sqPlusOne_mod, ho]

/-- For every `n ≥ 2`, if `n^2 + 1` is prime then `n` must be even. -/
theorem sq_plus_one_prime_ge5_even (n : Nat) (hn : n ≥ 2) (hp : IsPrime (sqPlusOne n)) :
    n % 2 = 0 := by
  have hgt2 : 2 < sqPlusOne n := by
    unfold sqPlusOne
    have hsq : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  have hndiv2 : sqPlusOne n % 2 ≠ 0 := hp.2 2 (by omega) hgt2
  have hnotodd : n % 2 ≠ 1 := fun ho => hndiv2 (sq_plus_one_odd_div2 n ho)
  omega

/-- For every `n ≥ 4`, if `n^2 + 1` is prime then `n % 10 ∈ {0, 4, 6}`
(eliminating 70% of all `n ≥ 4`). -/
theorem sq_plus_one_prime_ge17_mod10 (n : Nat) (hn : n ≥ 4) (hp : IsPrime (sqPlusOne n)) :
    n % 10 = 0 ∨ n % 10 = 4 ∨ n % 10 = 6 := by
  have heven : n % 2 = 0 := sq_plus_one_prime_ge5_even n (by omega) hp
  have hgt5 : 5 < sqPlusOne n := by
    unfold sqPlusOne
    have hsq : 4 * 4 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  have hndiv5 : sqPlusOne n % 5 ≠ 0 := hp.2 5 (by omega) hgt5
  have hmod5 : ¬(n % 5 = 2 ∨ n % 5 = 3) := fun h => hndiv5 ((sq_plus_one_mod5_div n).mpr h)
  omega

end NoetherSubstrate.BunyakovskySq1

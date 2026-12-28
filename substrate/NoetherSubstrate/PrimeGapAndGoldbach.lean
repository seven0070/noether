/-!
# Prime Gaps, Goldbach, Legendre, and Sophie Germain — Modular & Parity Filters

Pure core Lean 4.37.1 modular obstructions and interval-width lemmas for four
classic open prime-number frontiers:

1. **Twin Prime Conjecture** (`OPEN_UNSOLVED`):
   Every prime `p ≥ 5` satisfies `p % 6 = 1 ∨ p % 6 = 5`, forcing the midpoint
   `p + 1` of any twin-prime pair `(p, p + 2)` with `p ≥ 5` to satisfy
   `(p + 1) % 6 = 0`.
2. **Goldbach's Conjecture** (`OPEN_UNSOLVED`):
   Complete mod-6 residue classification of prime sums `p + q` for `p, q ≥ 5`,
   together with parity and lower bound `(p + q) % 2 = 0 ∧ p + q ≥ 10`.
3. **Legendre's Conjecture** (`OPEN_UNSOLVED`):
   Exact interval width `(n + 1)^2 - n^2 = 2 * n + 1` and existence of an odd
   integer strictly between `n^2` and `(n + 1)^2` for every `n ≥ 1`.
4. **Sophie Germain Primes** (`OPEN_UNSOLVED`):
   Every Sophie Germain prime `p ≥ 5` (where both `p` and `2 * p + 1` are prime)
   satisfies `p % 6 = 5`.

All four conjectures (Goldbach, Twin Primes, Legendre, and Sophie Germain)
remain `OPEN_UNSOLVED`; this module provides machine-checked modular and
interval structural lemmas with zero Mathlib and zero custom axioms.
-/

namespace NoetherSubstrate.PrimeGapAndGoldbach

/-- Elementary primality predicate on `Nat` using trial division. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ≥ 2 → d < p → p % d ≠ 0

/-! ## 1. Mod-6 Prime Classification and Twin Primes (`OPEN_UNSOLVED`) -/

/-- Every prime `p ≥ 5` is congruent to `1` or `5` modulo `6`. -/
theorem prime_ge5_mod6 (p : Nat) (hp : IsPrime p) (h5 : p ≥ 5) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := hp.2 2 (by omega) (by omega)
  have h3 : p % 3 ≠ 0 := hp.2 3 (by omega) (by omega)
  omega

/-- For any twin prime pair `(p, p + 2)` with `p ≥ 5`, the midpoint `p + 1` is divisible by `6`. -/
theorem twin_prime_ge5_mid_div6 (p : Nat) (hp : IsPrime p) (hp2 : IsPrime (p + 2)) (h5 : p ≥ 5) :
    (p + 1) % 6 = 0 := by
  have h1 := prime_ge5_mod6 p hp h5
  have h2 := prime_ge5_mod6 (p + 2) hp2 (by omega)
  omega

/-! ## 2. Goldbach Modular & Parity Filters (`OPEN_UNSOLVED`) -/

/-- Complete mod-6 classification for sums `p + q` of two primes `p, q ≥ 5`. -/
theorem goldbach_mod6_classification (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hp5 : p ≥ 5) (hq5 : q ≥ 5) :
    ((p + q) % 6 = 0 ∧ ((p % 6 = 1 ∧ q % 6 = 5) ∨ (p % 6 = 5 ∧ q % 6 = 1))) ∨
    ((p + q) % 6 = 2 ∧ p % 6 = 1 ∧ q % 6 = 1) ∨
    ((p + q) % 6 = 4 ∧ p % 6 = 5 ∧ q % 6 = 5) := by
  have hp6 := prime_ge5_mod6 p hp hp5
  have hq6 := prime_ge5_mod6 q hq hq5
  rcases hp6 with hp1 | hp5' <;> rcases hq6 with hq1 | hq5' <;> omega

/-- The sum of any two primes `p, q ≥ 5` is even and at least `10`. -/
theorem goldbach_even_sum_ge10 (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hp5 : p ≥ 5) (hq5 : q ≥ 5) :
    (p + q) % 2 = 0 ∧ p + q ≥ 10 := by
  have hp6 := prime_ge5_mod6 p hp hp5
  have hq6 := prime_ge5_mod6 q hq hq5
  omega

/-! ## 3. Legendre Interval Lemmas (`OPEN_UNSOLVED`) -/

/-- Exact width of the Legendre interval between consecutive squares `n^2` and `(n + 1)^2`. -/
theorem legendre_interval_width (n : Nat) :
    (n + 1) * (n + 1) - n * n = 2 * n + 1 := by
  have h : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- For every `n ≥ 1`, there exists an odd integer strictly between `n^2` and `(n + 1)^2`. -/
theorem legendre_interval_odd_exists (n : Nat) (hn : n ≥ 1) :
    ∃ k : Nat, n * n < 2 * k + 1 ∧ 2 * k + 1 < (n + 1) * (n + 1) := by
  have h : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  refine ⟨(n * n + 1) / 2, by omega, by omega⟩

/-! ## 4. Sophie Germain Prime Modular Filter (`OPEN_UNSOLVED`) -/

/-- Every Sophie Germain prime `p ≥ 5` (with `2 * p + 1` also prime) satisfies `p % 6 = 5`. -/
theorem sophie_germain_ge5_mod6 (p : Nat) (hp : IsPrime p) (hsg : IsPrime (2 * p + 1))
    (h5 : p ≥ 5) : p % 6 = 5 := by
  have hp6 := prime_ge5_mod6 p hp h5
  have hsg6 := prime_ge5_mod6 (2 * p + 1) hsg (by omega)
  omega

end NoetherSubstrate.PrimeGapAndGoldbach

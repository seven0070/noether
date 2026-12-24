/-
  Pure-kernel Lean 4 proof that ordinary R_3(x + 2y = 8z) >= 422.
  Uses the 6-interval avoiding 3-coloring of {1..421}:
    Color 2: [1,2], [22,58]
    Color 1: [3,7], [59,157]
    Color 0: [8,21], [158,421]

  NO `native_decide`, NO `sorry`, NO `Lean.ofReduceBool` — proved purely by `omega`.
-/

namespace NoetherExport

def r3_k8_interval_color (i : Nat) : Nat :=
  if 1 ≤ i ∧ i ≤ 2 then 2
  else if 3 ≤ i ∧ i ≤ 7 then 1
  else if 8 ≤ i ∧ i ≤ 21 then 0
  else if 22 ≤ i ∧ i ≤ 58 then 2
  else if 59 ≤ i ∧ i ≤ 157 then 1
  else 0

private theorem r3_c0 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 421) (hc : r3_k8_interval_color i = 0) :
    (8 ≤ i ∧ i ≤ 21) ∨ (158 ≤ i ∧ i ≤ 421) := by
  unfold r3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

private theorem r3_c1 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 421) (hc : r3_k8_interval_color i = 1) :
    (3 ≤ i ∧ i ≤ 7) ∨ (59 ≤ i ∧ i ≤ 157) := by
  unfold r3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

private theorem r3_c2 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 421) (hc : r3_k8_interval_color i = 2) :
    (1 ≤ i ∧ i ≤ 2) ∨ (22 ≤ i ∧ i ≤ 58) := by
  unfold r3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

theorem r3_k8_color_lt_3 (i : Nat) : r3_k8_interval_color i < 3 := by
  unfold r3_k8_interval_color
  repeat (first | split | omega)

theorem r3_k8_n421_no_mono (x y z : Nat)
    (hx : 1 ≤ x ∧ x ≤ 421)
    (hy : 1 ≤ y ∧ y ≤ 421)
    (hz : 1 ≤ z ∧ z ≤ 421)
    (heq : x + 2 * y = 8 * z)
    (hc1 : r3_k8_interval_color x = r3_k8_interval_color y)
    (hc2 : r3_k8_interval_color y = r3_k8_interval_color z) : False := by
  have hlt := r3_k8_color_lt_3 x
  match hcx : r3_k8_interval_color x with
  | 0 =>
    have hx' := r3_c0 hx hcx
    have hy' := r3_c0 hy (hc1.symm.trans hcx)
    have hz' := r3_c0 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' <;>
    rcases hy' with hy' | hy' <;>
    rcases hz' with hz' | hz' <;> omega
  | 1 =>
    have hx' := r3_c1 hx hcx
    have hy' := r3_c1 hy (hc1.symm.trans hcx)
    have hz' := r3_c1 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' <;>
    rcases hy' with hy' | hy' <;>
    rcases hz' with hz' | hz' <;> omega
  | 2 =>
    have hx' := r3_c2 hx hcx
    have hy' := r3_c2 hy (hc1.symm.trans hcx)
    have hz' := r3_c2 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' <;>
    rcases hy' with hy' | hy' <;>
    rcases hz' with hz' | hz' <;> omega
  | n + 3 => omega

end NoetherExport

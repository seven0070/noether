/-
  Pure-kernel Lean 4 proof that D_3(8) = R(x + 2y = 8z, 3; distinct) >= 786.
  Uses the 9-interval avoiding 3-coloring of {1..785} from paper/distinct_rado_x2y.md:
    Color 0: {1}, [3,5], [41,109], {785}
    Color 1: {2}, [6,14], [110,293]
    Color 2: [15,40], [294,784]

  NO `native_decide`, NO `sorry`, NO `Lean.ofReduceBool` — proved purely by `omega`.
-/

namespace NoetherExport

def d3_k8_interval_color (i : Nat) : Nat :=
  if i = 1 then 0
  else if i = 2 then 1
  else if 3 ≤ i ∧ i ≤ 5 then 0
  else if 6 ≤ i ∧ i ≤ 14 then 1
  else if 15 ≤ i ∧ i ≤ 40 then 2
  else if 41 ≤ i ∧ i ≤ 109 then 0
  else if 110 ≤ i ∧ i ≤ 293 then 1
  else if 294 ≤ i ∧ i ≤ 784 then 2
  else 0

private theorem d3_c0 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 785) (hc : d3_k8_interval_color i = 0) :
    i = 1 ∨ (3 ≤ i ∧ i ≤ 5) ∨ (41 ≤ i ∧ i ≤ 109) ∨ i = 785 := by
  unfold d3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

private theorem d3_c1 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 785) (hc : d3_k8_interval_color i = 1) :
    i = 2 ∨ (6 ≤ i ∧ i ≤ 14) ∨ (110 ≤ i ∧ i ≤ 293) := by
  unfold d3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

private theorem d3_c2 {i : Nat} (hi : 1 ≤ i ∧ i ≤ 785) (hc : d3_k8_interval_color i = 2) :
    (15 ≤ i ∧ i ≤ 40) ∨ (294 ≤ i ∧ i ≤ 784) := by
  unfold d3_k8_interval_color at hc
  repeat (first | (split at hc) | omega)

theorem d3_k8_color_lt_3 (i : Nat) : d3_k8_interval_color i < 3 := by
  unfold d3_k8_interval_color
  repeat (first | split | omega)

theorem d3_k8_n785_no_mono_distinct (x y z : Nat)
    (hx : 1 ≤ x ∧ x ≤ 785)
    (hy : 1 ≤ y ∧ y ≤ 785)
    (hz : 1 ≤ z ∧ z ≤ 785)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : x + 2 * y = 8 * z)
    (hc1 : d3_k8_interval_color x = d3_k8_interval_color y)
    (hc2 : d3_k8_interval_color y = d3_k8_interval_color z) : False := by
  have hlt := d3_k8_color_lt_3 x
  match hcx : d3_k8_interval_color x with
  | 0 =>
    have hx' := d3_c0 hx hcx
    have hy' := d3_c0 hy (hc1.symm.trans hcx)
    have hz' := d3_c0 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' | hx' | hx' <;>
    rcases hy' with hy' | hy' | hy' | hy' <;>
    rcases hz' with hz' | hz' | hz' | hz' <;> omega
  | 1 =>
    have hx' := d3_c1 hx hcx
    have hy' := d3_c1 hy (hc1.symm.trans hcx)
    have hz' := d3_c1 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' | hx' <;>
    rcases hy' with hy' | hy' | hy' <;>
    rcases hz' with hz' | hz' | hz' <;> omega
  | 2 =>
    have hx' := d3_c2 hx hcx
    have hy' := d3_c2 hy (hc1.symm.trans hcx)
    have hz' := d3_c2 hz ((hc1.trans hc2).symm.trans hcx)
    rcases hx' with hx' | hx' <;>
    rcases hy' with hy' | hy' <;>
    rcases hz' with hz' | hz' <;> omega
  | n + 3 => omega

end NoetherExport

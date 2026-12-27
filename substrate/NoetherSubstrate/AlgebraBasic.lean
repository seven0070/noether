namespace NoetherSubstrate.AlgebraBasic

/-- Lightweight monoid structure in pure core Lean 4. -/
structure MonoidStruct (G : Type u) where
  mul : G → G → G
  one : G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a

/-- Lightweight group structure extending `MonoidStruct`. -/
structure GroupStruct (G : Type u) extends MonoidStruct G where
  inv : G → G
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- Uniqueness of the identity element in a monoid. -/
theorem monoid_id_unique {G : Type u} (M : MonoidStruct G) {e : G}
    (he : ∀ x : G, M.mul e x = x) : e = M.one := by
  calc
    e = M.mul e M.one := (M.mul_one e).symm
    _ = M.one := he M.one

/-- Uniqueness of a right inverse in a group. -/
theorem group_inv_unique {G : Type u} (Gr : GroupStruct G) {a b : G}
    (h : Gr.mul a b = Gr.one) : b = Gr.inv a := by
  calc
    b = Gr.mul Gr.one b := (Gr.one_mul b).symm
    _ = Gr.mul (Gr.mul (Gr.inv a) a) b := by rw [Gr.inv_mul a]
    _ = Gr.mul (Gr.inv a) (Gr.mul a b) := Gr.mul_assoc (Gr.inv a) a b
    _ = Gr.mul (Gr.inv a) Gr.one := by rw [h]
    _ = Gr.inv a := Gr.mul_one (Gr.inv a)

/-- Socks-and-shoes identity: `(a * b)⁻¹ = b⁻¹ * a⁻¹`. -/
theorem group_sock_shoe {G : Type u} (Gr : GroupStruct G) (a b : G) :
    Gr.inv (Gr.mul a b) = Gr.mul (Gr.inv b) (Gr.inv a) := by
  symm
  apply group_inv_unique Gr
  calc
    Gr.mul (Gr.mul a b) (Gr.mul (Gr.inv b) (Gr.inv a))
        = Gr.mul a (Gr.mul b (Gr.mul (Gr.inv b) (Gr.inv a))) := Gr.mul_assoc a b _
    _ = Gr.mul a (Gr.mul (Gr.mul b (Gr.inv b)) (Gr.inv a)) := by rw [Gr.mul_assoc b (Gr.inv b) (Gr.inv a)]
    _ = Gr.mul a (Gr.mul Gr.one (Gr.inv a)) := by rw [Gr.mul_inv b]
    _ = Gr.mul a (Gr.inv a) := by rw [Gr.one_mul (Gr.inv a)]
    _ = Gr.one := Gr.mul_inv a

/-- Every group in which `x * x = 1` for all `x` is abelian. -/
theorem involutive_group_abelian {G : Type u} (Gr : GroupStruct G)
    (hinv : ∀ x : G, Gr.mul x x = Gr.one) (a b : G) :
    Gr.mul a b = Gr.mul b a := by
  have hself : ∀ x : G, Gr.inv x = x := fun x => (group_inv_unique Gr (hinv x)).symm
  calc
    Gr.mul a b = Gr.inv (Gr.mul a b) := (hself (Gr.mul a b)).symm
    _ = Gr.mul (Gr.inv b) (Gr.inv a) := group_sock_shoe Gr a b
    _ = Gr.mul b a := by rw [hself b, hself a]

/-- Brahmagupta-Fibonacci / Gaussian integer norm multiplicativity over `Int`. -/
theorem gaussian_norm_mul_int (a b c d : Int) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  grind

/-- Brahmagupta-Fibonacci / Gaussian norm multiplicativity over `Rat`. -/
theorem gaussian_norm_mul_rat (a b c d : Rat) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  grind

end NoetherSubstrate.AlgebraBasic

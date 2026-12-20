import G29LiteralRoleTransport

namespace RectangularH3.Packet
open scoped Matrix
noncomputable section

def relabelRoleKey {r n : ℕ} (e : Fin r ≃ Fin r) (v : Fin r ⊕ Fin n) :
    Fin r ⊕ Fin n := Sum.map e id v

def relabelRolePoints {r n : ℕ} (e : Fin r ≃ Fin r) (X : ListOf r n) :
    ListOf r n := X ∘ e.symm

theorem valAt_role_relabel {r n : ℕ} (e : Fin r ≃ Fin r) (X : ListOf r n)
    (v : Fin r ⊕ Fin n) :
    valAt (relabelRolePoints e X) (relabelRoleKey e v) = valAt X v := by
  cases v <;> simp [relabelRolePoints, relabelRoleKey, valAt]

/-- In the full-full repeat pattern the physical first/second axes do not
move. A point-label bijection transports both raw factors simultaneously;
only literal recipe readback and the third-axis label transport remain. -/
theorem wideBlock_surj_by_point_roles {a b c r : Nat} {G G' J J' : Type*}
    [DecidableEq G] [DecidableEq G'] [Fintype J] [Fintype J']
    (cl : Fin c → G) (cl' : Fin c → G') (g : G) (g' : G')
    (T : J → WideRow r a b c) (T' : J' → WideRow r a b c)
    (x : ListOf r a) (y : ListOf r b) (e : Fin r ≃ Fin r)
    (third : {k : Fin c // cl' k = g'} ≃ {k : Fin c // cl k = g})
    (col : J' ≃ J)
    (hrX : ∀ j, (T' j).1.1 = relabelRoleKey e (T (col j)).1.1)
    (hrY : ∀ j, (T' j).1.2 = relabelRoleKey e (T (col j)).1.2)
    (hrZ : ∀ j z, (T' j).2 z.val = (T (col j)).2 (third z).val)
    (h : Function.Surjective (wideBlock cl g T x y).mulVec) :
    Function.Surjective
      (wideBlock cl' g' T' (relabelRolePoints e x) (relabelRolePoints e y)).mulVec := by
  let row : WideBlockIndex cl' g' a b ≃ WideBlockIndex cl g a b :=
    Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) third)
  apply wideBlock_surj_by_role cl cl' g g' T T' x y
    (relabelRolePoints e x) (relabelRolePoints e y) row col
  · intro p j
    rw [hrX, valAt_role_relabel]
    rfl
  · intro p j
    rw [hrY, valAt_role_relabel]
    rfl
  · intro p j
    exact hrZ j p.2.2
  · exact h

#print axioms wideBlock_surj_by_point_roles
end
end RectangularH3.Packet

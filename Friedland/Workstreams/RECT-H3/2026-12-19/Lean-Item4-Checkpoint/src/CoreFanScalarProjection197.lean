import CoreFanLiteralBasisLift196

/-! The full scalar lift is independent for *any* private-slot
correction, because restriction is exactly the verified shear basis. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

variable {K Z : Type*} [Field K] {p s k T : ℕ}

noncomputable def scalarFirst197 (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (q : ScalarCell192 p s k) : Fin p ⊕ Fin s → K := by
  classical
  exact match q.1 with
  | .inr j => Pi.single (.inr j) 1
  | .inl i => if h : i ≠ mark q.2 then
      Pi.single (.inl i) 1+Pi.single (.inr (extra ⟨(i,q.2),h⟩).1) 1
    else Pi.single (.inl i) 1

noncomputable def scalarLift197 (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (shift : ScalarCell192 p s k → Z → K) (q : ScalarCell192 p s k) :
    ((Fin p ⊕ Fin s) × (Fin k ⊕ Z)) → K :=
  scalarCoreProduct196 (scalarFirst197 mark extra q) (Pi.single q.2 1) (shift q)

theorem scalarLift_project197 (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (shift : ScalarCell192 p s k → Z → K) (q : ScalarCell192 p s k) :
    coordinateRestrict196 (fun x : ScalarCell192 p s k => (x.1,Sum.inl x.2))
      (scalarLift197 mark extra shift q) = scalarReserveBasis192 K mark extra q := by
  classical
  change productVector196 (scalarFirst197 mark extra q) (Pi.single q.2 1) = _
  rcases q with ⟨i | j,l⟩
  · by_cases h : i ≠ mark l
    · let x : ReserveCell192 mark := ⟨(i,l),h⟩
      change productVector196 (scalarFirst197 mark extra (baseCell192 mark x))
        (Pi.single l 1) = scalarReserveBasis192 K mark extra (baseCell192 mark x)
      rw [scalarReserveBasis_nonmark192]
      simp only [scalarFirst197,baseCell192,x,dif_pos h]
      exact product_shear196 _ _ _
    · have he : i=mark l := not_ne_iff.mp h
      subst i
      rw [scalarReserveBasis_mark192]
      simp only [scalarFirst197,ne_self_iff_false]
      exact product_single196 _ _
  · rw [scalarReserveBasis_spare192]
    exact product_single196 _ _

theorem scalarLift_independent197 (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (shift : ScalarCell192 p s k → Z → K) :
    LinearIndependent K (scalarLift197 mark extra shift) := by
  apply LinearIndependent.of_comp <|
    coordinateRestrict196 (fun x : ScalarCell192 p s k => (x.1,Sum.inl x.2))
  have h : coordinateRestrict196 (fun x : ScalarCell192 p s k => (x.1,Sum.inl x.2)) ∘
      scalarLift197 mark extra shift = scalarReserveBasis192 K mark extra :=
    funext (scalarLift_project197 mark extra shift)
  rw [h]
  exact (scalarReserveBasis192 K mark extra).linearIndependent

#print axioms scalarLift_independent197
end RectangularH3.FortyEight.SmallWide

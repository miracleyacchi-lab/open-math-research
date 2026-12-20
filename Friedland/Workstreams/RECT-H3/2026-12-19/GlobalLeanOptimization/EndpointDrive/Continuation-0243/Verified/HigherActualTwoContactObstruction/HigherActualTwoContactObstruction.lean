import HigherActualTwoContactPivot

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial
open scoped BigOperators

abbrev TwoContactPhysicalCells (I J : Type*) :=
  {p : (Bool ⊕ I) × (Bool ⊕ J) // ¬ higherTwoMarkedDiagonal p}

/-- Original, explicit two-contact obstruction for a literal choice of E
columns: determinant of the E×E matrix of those unique joint cells. -/
noncomputable def higherTwoContactDet {I J : Type*} {E : ℕ}
    (j : Fin E ↪ TwoContactCells I J) :
    MvPolynomial (Fin E × TwoContactPhysicalCells I J) ℂ :=
  (Matrix.of fun (h r : Fin E) => X (h,higherTwoContactCell (j r))).det

theorem higherTwoContactDet_nonzero {I J : Type*} {E : ℕ}
    (j : Fin E ↪ TwoContactCells I J) : higherTwoContactDet j ≠ 0 := by
  classical
  let z : Fin E × TwoContactPhysicalCells I J → ℂ :=
    fun (h,c) => if c = higherTwoContactCell (j h) then 1 else 0
  have h : eval z (higherTwoContactDet j) = 1 := by
    unfold higherTwoContactDet
    rw [(eval z).map_det,RingHom.mapMatrix_apply]
    have he : ((Matrix.of fun (h r : Fin E) =>
        X (h,higherTwoContactCell (j r))).map (eval z)) = 1 := by
      ext h r
      simp only [Matrix.map_apply,Matrix.of_apply,eval_X]
      change (if higherTwoContactCell (j r) = higherTwoContactCell (j h) then 1 else 0) = _
      simp [Matrix.one_apply,higherTwoContactCell.injective.eq_iff,j.injective.eq_iff,eq_comm]
    rw [he,Matrix.det_one]
  intro hz
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem higherTwoContactDet_rules_out_common {I J : Type*} {E : ℕ}
    (j : Fin E ↪ TwoContactCells I J)
    (z : Fin E × TwoContactPhysicalCells I J → ℂ)
    (hz : eval z (higherTwoContactDet j) ≠ 0)
    (ell : (Fin E → ℂ) →ₗ[ℂ] ℂ)
    (normal : ∀ u : TwoContactCells I J, ell (fun h => z (h,higherTwoContactCell u)) = 0) :
    ell = 0 := by
  let Q : Matrix (Fin E) (Fin E) ℂ :=
    Matrix.of fun h r => z (h,higherTwoContactCell (j r))
  have hQ : eval z (higherTwoContactDet j) = Q.det := by
    unfold higherTwoContactDet
    rw [(eval z).map_det,RingHom.mapMatrix_apply]
    congr 1
    ext h r
    simp [Q,Matrix.map_apply]
  have hs : Function.Surjective Q.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hQ ▸ hz)))
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := hs x
  have he : Q.mulVec v = ∑ r, v r • (fun h => z (h,higherTwoContactCell (j r))) := by
    funext h
    simp [Matrix.mulVec,dotProduct,Q,Finset.sum_apply,mul_comm]
  rw [he,map_sum]
  simp [map_smul,normal]

#print axioms higherTwoContactDet_nonzero
#print axioms higherTwoContactDet_rules_out_common
end RectangularH3.LowDeficit

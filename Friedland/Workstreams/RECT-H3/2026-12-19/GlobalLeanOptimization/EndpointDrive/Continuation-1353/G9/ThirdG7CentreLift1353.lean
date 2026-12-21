import ThirdG9RankPivot1312

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype J] [Fintype P] [DecidableEq P]

noncomputable def actualCentreLiftCoords (U : Matrix J P K) (r : P → J)
    (x : J → K) : P → K :=
  (U.submatrix r id)⁻¹ *ᵥ (x ∘ r)

omit [Fintype J] in
theorem actualCentreLift_read (U : Matrix J P K) (r : P → J)
    (hd : (U.submatrix r id).det ≠ 0) (x : J → K) :
    (U *ᵥ actualCentreLiftCoords U r x) ∘ r = x ∘ r := by
  change (U.submatrix r id) *ᵥ ((U.submatrix r id)⁻¹ *ᵥ (x ∘ r)) = x ∘ r
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

theorem actualCentreLift_erase (M : Matrix I J K) (U : Matrix J P K)
    (r : P → J) (hd : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0)
    (x : J → K) (hx : M *ᵥ x = 0) :
    M *ᵥ (x - U *ᵥ actualCentreLiftCoords U r x) = 0 ∧
      (x - U *ᵥ actualCentreLiftCoords U r x) ∘ r = 0 := by
  constructor
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMU, hx]
    simp
  · funext p
    change x (r p) - (U *ᵥ actualCentreLiftCoords U r x) (r p) = 0
    rw [show (U *ᵥ actualCentreLiftCoords U r x) (r p) = x (r p) from
      congrFun (actualCentreLift_read U r hd x) p, sub_self]

omit [Fintype J] in
/-- Membership in the actual centre span is precisely the zero
representative of this deterministic quotient chart. -/
theorem actual_centre_representative_zero_iff (U : Matrix J P K) (r : P → J)
    (hd : (U.submatrix r id).det ≠ 0) (x : J → K) :
    x - U *ᵥ actualCentreLiftCoords U r x = 0 ↔ ∃ z, U *ᵥ z = x := by
  constructor
  · intro h
    exact ⟨actualCentreLiftCoords U r x, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨z,rfl⟩
    have h : actualCentreLiftCoords U r (U *ᵥ z) = z := by
      change (U.submatrix r id)⁻¹ *ᵥ ((U.submatrix r id) *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
        Matrix.one_mulVec]
    rw [h, sub_self]

/-- The actual preceding-centre columns are in the annihilator (M U = 0).
Every lift is unique: subtract the column combination specified by the
invertible original pivot, leaving a representative with zero pivot rows. -/
noncomputable def actualCentreLiftChart (M : Matrix I J K) (U : Matrix J P K)
    (r : P → J) (hd : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0) :
    {x // M *ᵥ x = 0} ≃ ((P → K) × {x // M *ᵥ x = 0 ∧ x ∘ r = 0}) where
  toFun x := (actualCentreLiftCoords U r x.val,
    ⟨x.val - U *ᵥ actualCentreLiftCoords U r x.val,
      actualCentreLift_erase M U r hd hMU x.val x.property⟩)
  invFun w := ⟨w.2.val + U *ᵥ w.1, by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMU, w.2.property.1]
    simp⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv w := by
    have h : actualCentreLiftCoords U r (w.2.val + U *ᵥ w.1) = w.1 := by
      have hs : (w.2.val + U *ᵥ w.1) ∘ r = (U.submatrix r id) *ᵥ w.1 := by
        funext p
        change w.2.val (r p) + _ = _
        rw [show w.2.val (r p) = 0 from congrFun w.2.property.2 p, zero_add]
        rfl
      rw [actualCentreLiftCoords, hs, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
    refine Prod.ext h (Subtype.ext ?_)
    change w.2.val + U *ᵥ w.1 - U *ᵥ actualCentreLiftCoords U r (w.2.val + U *ᵥ w.1) =
      w.2.val
    rw [h, add_sub_cancel_right]

#print axioms actualCentreLiftChart
#print axioms actual_centre_representative_zero_iff
end RectangularH3.ThirdG9

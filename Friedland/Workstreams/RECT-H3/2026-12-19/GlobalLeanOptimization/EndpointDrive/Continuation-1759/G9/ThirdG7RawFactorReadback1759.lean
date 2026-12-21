import ThirdG7OriginalCenter1353
import ThirdG7DonorCoordinates1445

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P]

/-- The original effective evaluation recovers its raw factor from the
same model and the original nonpivot labels. The target need not be zero. -/
noncomputable def g7AffinePivotFill {N : Type*} [Fintype N]
    (A : Matrix P N K) (c : P ↪ N) (v : P → K)
    (z : {j // j ∉ Set.range c} → K) : N → K := by
  classical
  let e := centrePivotPartition c c.injective
  let A₀ := A.submatrix id c
  let A₁ : Matrix P {j // j ∉ Set.range c} K := A.submatrix id Subtype.val
  exact Sum.elim (A₀⁻¹ *ᵥ (v - A₁ *ᵥ z)) z ∘ e.symm

omit [Fintype I] [Fintype J] in
theorem g7_affine_pivot_fill_recovers {N : Type*} [Fintype N]
    (A : Matrix P N K) (c : P ↪ N) (v : P → K)
    (hA : (A.submatrix id c).det ≠ 0) (x : N → K)
    (hx : A *ᵥ x = v) :
    g7AffinePivotFill A c v (fun j => x j.val) = x := by
  classical
  let e := centrePivotPartition c c.injective
  let B := A.submatrix id e
  let u := x ∘ c
  let z : {j // j ∉ Set.range c} → K := fun j => x j.val
  have hInl : ∀ p, e (.inl p) = c p := centrePivotPartition_read c c.injective
  have hInr (j : {j // j ∉ Set.range c}) : e (.inr j) = j.val := by
    simp [e,centrePivotPartition]
    rfl
  have hSplit : Sum.elim u z = x ∘ e := by
    funext j
    cases j with
    | inl p => exact (congrArg x (hInl p)).symm
    | inr q => exact (congrArg x (hInr q)).symm
  have hL : B.submatrix id Sum.inl = A.submatrix id c := by
    ext i p
    change A i (e (.inl p)) = A i (c p)
    rw [hInl]
  have hR : B.submatrix id Sum.inr = A.submatrix id Subtype.val := by
    ext i q
    change A i (e (.inr q)) = A i q.val
    rw [hInr]
  have hb : B *ᵥ Sum.elim u z = v := by
    rw [hSplit]
    change A.submatrix id e *ᵥ (x ∘ e) = v
    rw [Matrix.submatrix_mulVec_equiv]
    have hE : (x ∘ e) ∘ e.symm = x := by funext j; simp
    rw [hE,hx]
    rfl
  change B.submatrix id id *ᵥ Sum.elim u z = v at hb
  rw [centre_pivot_rows_split B id u z,hL,hR] at hb
  have hLin : (A.submatrix id c) *ᵥ u =
      v - (A.submatrix id Subtype.val) *ᵥ z := eq_sub_iff_add_eq.mpr hb
  have hSolved : (A.submatrix id c)⁻¹ *ᵥ
      (v - (A.submatrix id Subtype.val) *ᵥ z) = u := by
    rw [← hLin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  change Sum.elim ((A.submatrix id c)⁻¹ *ᵥ
      (v - (A.submatrix id Subtype.val) *ᵥ z)) z ∘ e.symm = x
  rw [hSolved,hSplit]
  funext j
  simp

/-- The two radical lifts in the original donor factors use the
complementary ORIGINAL row and column labels, with no hidden variables. -/
theorem g7_original_donor_raw_readback (M : Matrix I J K) (r : P ↪ I) (c : P ↪ J)
    (hp : (M.submatrix r c).det ≠ 0) (x : I → K) (y : J → K) :
    g7AffinePivotFill (M.submatrix id c)ᵀ r
      (donorFirstCoords M c x) (fun j => x j.val) = x ∧
    g7AffinePivotFill (M.submatrix r id) c
      ((M.submatrix r c) *ᵥ donorSecondCoords M r c y) (fun j => y j.val) = y := by
  constructor
  · apply g7_affine_pivot_fill_recovers
    · change ((M.submatrix r c)ᵀ).det ≠ 0
      rwa [Matrix.det_transpose]
    · rw [Matrix.mulVec_transpose]
      rfl
  · apply g7_affine_pivot_fill_recovers _ _ _ hp
    rw [donorSecondCoords, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp),
      Matrix.one_mulVec]

#print axioms g7_original_donor_raw_readback
end RectangularH3.ThirdG9

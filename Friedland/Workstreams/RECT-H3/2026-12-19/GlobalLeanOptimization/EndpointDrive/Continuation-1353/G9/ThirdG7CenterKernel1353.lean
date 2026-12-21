import ThirdG9RankPivot1312
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K] {I P Q : Type*}
  [Fintype I] [Fintype P] [Fintype Q] [DecidableEq P]

/-- The rows belong to the real preceding centre roster. The chosen columns
are the left part after reindexing by its pivot and complement. -/
theorem centre_kernel_iff_pivot_rows (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (hr : M.rank = Fintype.card P) (hd : (M.submatrix r Sum.inl).det ≠ 0)
    (y : P ⊕ Q → K) :
    M *ᵥ y = 0 ↔ M.submatrix r id *ᵥ y = 0 := by
  constructor
  · intro h
    funext p
    exact congrFun h (r p)
  · intro h
    rw [actual_rank_pivot_reconstruct M r Sum.inl hr hd,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
    simp

omit [Fintype I] [DecidableEq P] in
theorem centre_pivot_rows_split (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (u : P → K) (z : Q → K) :
    M.submatrix r id *ᵥ Sum.elim u z =
      M.submatrix r Sum.inl *ᵥ u + M.submatrix r Sum.inr *ᵥ z := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

noncomputable def centreKernelFill (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (z : Q → K) : P ⊕ Q → K :=
  Sum.elim ((M.submatrix r Sum.inl)⁻¹ *ᵥ (-(M.submatrix r Sum.inr *ᵥ z))) z

theorem centre_kernel_fill_mem (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (hr : M.rank = Fintype.card P) (hd : (M.submatrix r Sum.inl).det ≠ 0)
    (z : Q → K) :
    M *ᵥ centreKernelFill M r z = 0 := by
  apply (centre_kernel_iff_pivot_rows M r hr hd _).2
  rw [centreKernelFill, centre_pivot_rows_split, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  exact neg_add_cancel _

theorem centre_kernel_fill_readback (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (hr : M.rank = Fintype.card P) (hd : (M.submatrix r Sum.inl).det ≠ 0)
    (y : P ⊕ Q → K) (hy : M *ᵥ y = 0) :
    centreKernelFill M r (fun q => y (.inr q)) = y := by
  have h := (centre_kernel_iff_pivot_rows M r hr hd y).1 hy
  have hsplit : Sum.elim (fun p => y (.inl p)) (fun q => y (.inr q)) = y :=
    funext fun j => by cases j <;> rfl
  rw [← hsplit, centre_pivot_rows_split] at h
  have he := eq_neg_of_add_eq_zero_left h
  have hu : (M.submatrix r Sum.inl)⁻¹ *ᵥ (-(M.submatrix r Sum.inr *ᵥ fun q => y (.inr q))) =
      (fun p => y (.inl p)) := by
    rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  funext j
  cases j with
  | inl p => exact congrFun hu p
  | inr q => rfl

/-- Exact inverse for the original centre equations on this pivot chart. -/
noncomputable def centreKernelChart (M : Matrix I (P ⊕ Q) K) (r : P → I)
    (hr : M.rank = Fintype.card P) (hd : (M.submatrix r Sum.inl).det ≠ 0) :
    {y // M *ᵥ y = 0} ≃ (Q → K) where
  toFun y q := y.val (.inr q)
  invFun z := ⟨centreKernelFill M r z, centre_kernel_fill_mem M r hr hd z⟩
  left_inv y := Subtype.ext (centre_kernel_fill_readback M r hr hd y.val y.property)
  right_inv _ := rfl

#print axioms centreKernelChart
end RectangularH3.ThirdG9

import ThirdG9RankPivot1312
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

def donorFirstCoords (M : Matrix I J K) (c : P → J) (x : I → K) : P → K :=
  x ᵥ* M.submatrix id c

noncomputable def donorSecondCoords (M : Matrix I J K) (r : P → I)
    (c : P → J) (y : J → K) : P → K :=
  (M.submatrix r c)⁻¹ *ᵥ (M.submatrix r id *ᵥ y)

theorem donor_coords_literal_eval (M : Matrix I J K) (r : P → I) (c : P → J)
    (hr : M.rank = Fintype.card P) (hA : (M.submatrix r c).det ≠ 0)
    (x : I → K) (y : J → K) :
    dotProduct x (M *ᵥ y) =
      dotProduct (donorFirstCoords M c x) (donorSecondCoords M r c y) := by
  conv_lhs => rw [actual_rank_pivot_reconstruct M r c hr hA]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact Matrix.dotProduct_mulVec _ _ _

private theorem donor_surj_of_row_pivot (B : Matrix P J K) (c : P → J)
    (hA : (B.submatrix id c).det ≠ 0) :
    Function.Surjective B.mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change B.rank = Module.finrank K (P → K)
  rw [Module.finrank_pi]
  exact le_antisymm (B.rank_le_card_height)
    ((Matrix.rank_of_det_ne_zero hA).symm.le.trans (B.rank_submatrix_le id c))

omit [Fintype J] in
theorem donor_first_coords_surj (M : Matrix I J K) (r : P → I) (c : P → J)
    (hA : (M.submatrix r c).det ≠ 0) :
    Function.Surjective (donorFirstCoords M c) := by
  have ht : (((M.submatrix id c)ᵀ).submatrix id r).det ≠ 0 := by
    change ((M.submatrix r c)ᵀ).det ≠ 0
    rw [Matrix.det_transpose]
    exact hA
  have hs := donor_surj_of_row_pivot _ r ht
  intro u
  obtain ⟨x,hx⟩ := hs u
  change ((M.submatrix id c)ᵀ) *ᵥ x = u at hx
  rw [Matrix.mulVec_transpose] at hx
  exact ⟨x, hx⟩

omit [Fintype I] in
theorem donor_second_coords_surj (M : Matrix I J K) (r : P → I) (c : P → J)
    (hA : (M.submatrix r c).det ≠ 0) :
    Function.Surjective (donorSecondCoords M r c) := by
  intro u
  obtain ⟨y,hy⟩ := donor_surj_of_row_pivot (M.submatrix r id) c hA
    ((M.submatrix r c) *ᵥ u)
  refine ⟨y,?_⟩
  change (M.submatrix r id) *ᵥ y = (M.submatrix r c) *ᵥ u at hy
  rw [donorSecondCoords, hy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]

#print axioms donor_coords_literal_eval
#print axioms donor_first_coords_surj
#print axioms donor_second_coords_surj
end RectangularH3.ThirdG9

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.ThirdG9
open Matrix

variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- Row and column slices of the original matrix suffice on an invertible
rank-sized pivot; coordinate labels are unchanged. -/
theorem actual_rank_pivot_reconstruct (M : Matrix I J K) (r : P → I) (c : P → J)
    (hrank : M.rank = Fintype.card P) (hp : (M.submatrix r c).det ≠ 0) :
    M = (M.submatrix id c) * ((M.submatrix r c)⁻¹ * M.submatrix r id) := by
  let B : Matrix I P K := M.submatrix id c
  let A : Matrix P P K := M.submatrix r c
  have hP : A.rank = Fintype.card P := Matrix.rank_of_det_ne_zero hp
  have hAB : A.rank ≤ B.rank := Matrix.rank_submatrix_le B r id
  have hBM : B.rank ≤ M.rank := Matrix.rank_submatrix_le M id c
  have hspan : Submodule.span K (Set.range B.col) =
      Submodule.span K (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (fun v ⟨j,hj⟩ => ⟨c j,hj⟩)
    · rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols, hrank, ← hP]
      exact hAB
  ext i j
  have hj : M.col j ∈ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin, hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hj
  change B *ᵥ z = M.col j at hz
  have ha : A *ᵥ z = (M.submatrix r id).col j := by
    funext p
    exact congrFun hz (r p)
  have hinv : A⁻¹ *ᵥ (M.submatrix r id).col j = z := by
    rw [← ha, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
      Matrix.one_mulVec]
  have hcol : (B * (A⁻¹ * M.submatrix r id)).col j = M.col j := by
    change B *ᵥ (A⁻¹ *ᵥ (M.submatrix r id).col j) = M.col j
    rw [hinv, hz]
  exact (congrFun hcol i).symm

#print axioms actual_rank_pivot_reconstruct
end RectangularH3.ThirdG9

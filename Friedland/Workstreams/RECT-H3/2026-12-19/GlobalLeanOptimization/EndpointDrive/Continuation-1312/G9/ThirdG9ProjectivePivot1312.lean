import ThirdG9RankPivot1312

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- Projective normalization on a prescribed nonzero pivot entry.
Both rank and pivot admissibility survive the rescaling. -/
theorem projective_rank_pivot_normalize (M : Matrix I J K) (r : P → I) (c : P → J)
    (u v : P) (hentry : M (r u) (c v) ≠ 0)
    (hrank : M.rank = Fintype.card P) (hp : (M.submatrix r c).det ≠ 0) :
    let N := (M (r u) (c v))⁻¹ • M
    N (r u) (c v) = 1 ∧
    N.rank = Fintype.card P ∧ (N.submatrix r c).det ≠ 0 ∧
    N = (N.submatrix id c) * ((N.submatrix r c)⁻¹ * N.submatrix r id) := by
  dsimp only
  let k := (M (r u) (c v))⁻¹
  let N := k • M
  have hk : k ≠ 0 := inv_ne_zero hentry
  have he : N (r u) (c v) = 1 := inv_mul_cancel₀ hentry
  have hr : N.rank = Fintype.card P :=
    (Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hk)).trans hrank
  have hd : (N.submatrix r c).det ≠ 0 := by
    change (k • M.submatrix r c).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hk) hp
  exact ⟨he, hr, hd, actual_rank_pivot_reconstruct N r c hr hd⟩

end RectangularH3.ThirdG9

#print axioms RectangularH3.ThirdG9.projective_rank_pivot_normalize

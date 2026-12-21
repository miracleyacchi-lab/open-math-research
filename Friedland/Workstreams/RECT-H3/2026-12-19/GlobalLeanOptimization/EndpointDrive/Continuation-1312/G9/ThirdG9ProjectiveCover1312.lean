import ThirdG9ProjectivePivot1312
import ThirdG9PivotCover1312

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]

/-- Every positive-rank original matrix enters a normalized pivot chart.
The chosen normalizing coordinate actually belongs to the chosen pivot. -/
theorem actual_projective_pivot_cover (M : Matrix I J K) (hpos : 0 < M.rank) :
    ∃ (r : Fin M.rank → I) (c : Fin M.rank → J) (u v : Fin M.rank),
      Function.Injective r ∧ Function.Injective c ∧ M (r u) (c v) ≠ 0 ∧
      let N := (M (r u) (c v))⁻¹ • M
      N (r u) (c v) = 1 ∧
      N.rank = M.rank ∧ (N.submatrix r c).det ≠ 0 ∧
      N = (N.submatrix id c) * ((N.submatrix r c)⁻¹ * N.submatrix r id) := by
  classical
  obtain ⟨r,c,hr,hc,hd⟩ := actual_rank_pivot_exists M
  have he : ∃ u v, M (r u) (c v) ≠ 0 := by
    by_contra! h
    have hz : M.submatrix r c = 0 := by
      ext u v
      exact h u v
    let _ : Nonempty (Fin M.rank) := ⟨⟨0,hpos⟩⟩
    exact hd (by rw [hz, Matrix.det_zero])
  obtain ⟨u,v,h⟩ := he
  have hcard : M.rank = Fintype.card (Fin M.rank) := by simp
  refine ⟨r,c,u,v,hr,hc,h,?_⟩
  simpa using projective_rank_pivot_normalize M r c u v h hcard hd

#print axioms actual_projective_pivot_cover
end RectangularH3.ThirdG9

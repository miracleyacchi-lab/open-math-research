import ThirdG9RankPivot1312

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- In the chart retain all selected rows except the normalized entry, and
the selected columns only on the complementary rows. No duplicated pivot
entry is counted. -/
theorem normalized_pivot_coordinates_separate (M N : Matrix I J K)
    (r : P → I) (c : P → J) (u v : P)
    (hrM : M.rank = Fintype.card P) (hrN : N.rank = Fintype.card P)
    (hM : (M.submatrix r c).det ≠ 0) (hN : (N.submatrix r c).det ≠ 0)
    (hnM : M (r u) (c v) = 1) (hnN : N (r u) (c v) = 1)
    (hrows : ∀ a j, (a,j) ≠ (u,c v) → M (r a) j = N (r a) j)
    (hcols : ∀ i, i ∉ Set.range r → ∀ b, M i (c b) = N i (c b)) :
    M = N := by
  classical
  have hrow (a : P) (j : J) : M (r a) j = N (r a) j := by
    by_cases h : (a,j) = (u,c v)
    · have ha : a = u := congrArg Prod.fst h
      have hj : j = c v := congrArg Prod.snd h
      subst a
      subst j
      exact hnM.trans hnN.symm
    · exact hrows a j h
  have hc : M.submatrix id c = N.submatrix id c := by
    ext i b
    by_cases h : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := h
      exact hrow a (c b)
    · exact hcols i h b
  have hp : M.submatrix r c = N.submatrix r c := by
    ext a b
    exact hrow a (c b)
  have hR : M.submatrix r id = N.submatrix r id := by
    ext a j
    exact hrow a j
  calc
    M = _ := actual_rank_pivot_reconstruct M r c hrM hM
    _ = (N.submatrix id c) * ((N.submatrix r c)⁻¹ * N.submatrix r id) := by rw [hc, hp, hR]
    _ = N := (actual_rank_pivot_reconstruct N r c hrN hN).symm

#print axioms normalized_pivot_coordinates_separate
end RectangularH3.ThirdG9

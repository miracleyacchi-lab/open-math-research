import ThirdG9RankPivot1312

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

abbrev PivotSlots (r : P → I) (u : P) (j : J) :=
  {p : P × J // p ≠ (u,j)} ⊕ ({i : I // i ∉ Set.range r} × P)

/-- Read free coordinates, retaining neither the duplicate entries in the
pivot columns nor the normalized entry. -/
def readPivotSlots (M : Matrix I J K) (r : P → I) (c : P → J) (u v : P) :
    PivotSlots r u (c v) → K
  | .inl a => M (r a.val.1) a.val.2
  | .inr b => M b.1.val (c b.2)

/-- The three slices used by the chart are coordinate projections and one
constant. Only the inverse of the pivot matrix introduces a denominator. -/
noncomputable def pivotRows (r : P → I) (c : P → J) (u v : P)
    (z : PivotSlots r u (c v) → K) : Matrix P J K := by
  classical
  exact fun a j => if h : (a,j) = (u,c v) then 1 else z (.inl ⟨(a,j),h⟩)

noncomputable def pivotCols (r : P → I) (c : P → J) (u v : P)
    (z : PivotSlots r u (c v) → K) : Matrix I P K := by
  classical
  exact fun i b => if h : i ∈ Set.range r
    then pivotRows r c u v z (Classical.choose h) (c b)
    else z (.inr (⟨i,h⟩,b))

noncomputable def pivotRationalImage (r : P → I) (c : P → J) (u v : P)
    (z : PivotSlots r u (c v) → K) : Matrix I J K :=
  pivotCols r c u v z *
    (((pivotRows r c u v z).submatrix id c)⁻¹ * pivotRows r c u v z)

theorem normalized_mem_pivot_rational_image (M : Matrix I J K)
    (r : P → I) (c : P → J) (u v : P) (hn : M (r u) (c v) = 1)
    (hr : M.rank = Fintype.card P) (hp : (M.submatrix r c).det ≠ 0) :
    pivotRationalImage r c u v (readPivotSlots M r c u v) = M := by
  classical
  have hrow : pivotRows r c u v (readPivotSlots M r c u v) = M.submatrix r id := by
    ext a j
    unfold pivotRows
    split
    · rename_i h
      have ha : a = u := congrArg Prod.fst h
      have hj : j = c v := congrArg Prod.snd h
      subst a
      subst j
      exact hn.symm
    · rfl
  have hcol : pivotCols r c u v (readPivotSlots M r c u v) = M.submatrix id c := by
    ext i b
    unfold pivotCols
    split
    · rename_i h
      rw [hrow]
      change M (r (Classical.choose h)) (c b) = M i (c b)
      rw [Classical.choose_spec h]
    · rfl
  unfold pivotRationalImage
  rw [hcol,hrow]
  exact (actual_rank_pivot_reconstruct M r c hr hp).symm

#print axioms normalized_mem_pivot_rational_image
end RectangularH3.ThirdG9

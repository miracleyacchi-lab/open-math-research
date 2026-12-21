import ThirdG7PrefixStepPath1759
import ThirdG7RankPath1759

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]
variable {n : ℕ}

/-- Evaluate both actual prefix rank states of the original donor chart
by a finite sum of physical selected-centre increments, with no duplicate
label count. The right rank uses the same V-frame as the actual left
annihilator, not a separately chosen chart. -/
theorem g7_literal_prefix_rank_accounting
    (M : Matrix I J K) (r : P → I) (c : P → J)
    (sel : Fin n → Prop) [DecidablePred sel]
    (U : Fin n → I → K) (V : Fin n → J → K) (j : Fin n) :
    let x := fun a => donorFirstCoords M c (U a)
    let y := fun a => donorSecondCoords M r c (V a)
    (g7PrefixL M c sel U j).rank =
      (∑ k ∈ Finset.range j.val, g7OriginalRankIncrement (K := K) sel x k) ∧
    (g7PrefixR M r c sel V j).rank =
      (∑ k ∈ Finset.range j.val, g7OriginalRankIncrement (K := K) sel y k) := by
  classical
  dsimp only
  constructor
  · rw [Matrix.rank_eq_finrank_span_cols]
    exact g7_original_rank_path_sum sel (fun a => donorFirstCoords M c (U a)) j.val j.isLt.le
  · rw [← Matrix.rank_transpose (g7PrefixR M r c sel V j), Matrix.rank_eq_finrank_span_cols]
    exact g7_original_rank_path_sum sel (fun a => donorSecondCoords M r c (V a)) j.val j.isLt.le

#print axioms g7_literal_prefix_rank_accounting
end RectangularH3.ThirdG9

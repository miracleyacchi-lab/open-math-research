import MatrixBlock26
import SplitSupported26
import SplitShare26

namespace RectangularH3.Split26
set_option linter.unusedSimpArgs false
variable {I J K L R S A U B V C : Type*} [DecidableEq I] [DecidableEq J]
  [DecidableEq K] [DecidableEq L]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype R] [Fintype S] [Fintype A] [Fintype U] [Fintype B] [Fintype V] [Fintype C]

/-- Gluing genuine shared columns, after the simultaneous generic specialization. -/
theorem realized_split (hL : Realized I J K R A B (C ⊕ S))
    (hR : Realized I J L S U V (C ⊕ R)) :
    Realized I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C := by
  obtain ⟨p,hp,hq⟩ := realize_children hL hR
  refine ⟨zeroInactive p, ?_⟩
  exact glue_by_equiv rowSplit colSplit _ _ _ hp hq
    (left_left p) (left_right p) (right_left p) (right_right p)

#print axioms realized_split
end RectangularH3.Split26

import Case3aScope0848
import SharedSpineCase3aFinalActualRelink1159

namespace RectangularH3.Backwards107
theorem case3a_local_grid_abstract_0848 [IsAlgClosed ℂ] {a b c : ℕ}
    (hs : Strict a b c) (h : sharedSpineCase3aHighHit0848 a b c) :
    GridSpan a b c (expected a b c) :=
  SharedSpine.Literal.actual_case3a_grid hs h.1 h.2.1 ((halfGuard_original_iff0848 _ _).mpr h.2.2)

#print axioms case3a_local_grid_abstract_0848
end RectangularH3.Backwards107

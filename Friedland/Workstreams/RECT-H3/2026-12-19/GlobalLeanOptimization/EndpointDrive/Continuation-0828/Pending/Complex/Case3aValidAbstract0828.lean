import Reuse107
import SharedSpineCase3aFinalActual

namespace RectangularH3.Backwards107

def sharedSpineCase3aHit0828 : Scope := fun a b c =>
  13 ≤ a ∧ L a b + 10 ≤ deficit a b c ∧ 2*(deficit a b c-b) ≤ b

theorem valid_shared_spine_case3a_abstract_0828 [IsAlgClosed ℂ] :
    Valid sharedSpineCase3aHit0828 := by
  intro a b c hs h
  exact SharedSpine.Literal.actual_case3a_grid hs h.1 h.2.1 h.2.2

#print axioms valid_shared_spine_case3a_abstract_0828
end RectangularH3.Backwards107

import OfficialAfterThirdWingA16Fifth0828
import SharedSpineCase3aFinalActual
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace RectangularH3.Backwards107

def sharedSpineCase3aHit0828 : Scope := fun a b c =>
  13 ≤ a ∧ L a b + 10 ≤ deficit a b c ∧ 2*(deficit a b c-b) ≤ b

theorem valid_shared_spine_case3a_0828 : Valid sharedSpineCase3aHit0828 := by
  intro a b c hs h
  exact SharedSpine.Literal.actual_case3a_grid hs h.1 h.2.1 h.2.2

abbrev scopeAfterWingA16Fifth0828 := afterHit scopeAfterWingA16Fourth0828 thirdWingA16FifthHit0828

theorem official_after_shared_spine_case3a_ends_0828 :
    H3Exact ↔ Ends (afterHit scopeAfterWingA16Fifth0828 sharedSpineCase3aHit0828) :=
  official_after_third_wing_a16_fifth_ends_0828.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_shared_spine_case3a_0828)).trans all_iff_ends)

#print axioms valid_shared_spine_case3a_0828
#print axioms official_after_shared_spine_case3a_ends_0828
end RectangularH3.Backwards107

import OfficialAfterThirdWingA17Third0959
import OddSecondActual1000

namespace RectangularH3.Backwards107

abbrev scopeAfterCase3aTwoOddA17Third1000 :=
  afterHit scopeAfterThirdWingA17Third0959 sharedSpineCase3aTwoOddResidualHit1000

theorem official_after_a17_third_and_case3a_two_odd_1000 :
    H3Exact ↔ Ends scopeAfterCase3aTwoOddA17Third1000 := by
  have h : Valid sharedSpineCase3aTwoOddResidualHit1000 := by
    intro a b c hs hit
    exact case3a_two_odd_residual_grid_1000 hs hit
  exact official_after_third_wing_a17_third_0959.trans
    ((all_iff_ends.symm.trans (afterHit_iff h)).trans all_iff_ends)

#print axioms official_after_a17_third_and_case3a_two_odd_1000

end RectangularH3.Backwards107

import OfficialAfterThirdWingA17Second0925
import Case3aLowInteger0925

namespace RectangularH3.Backwards107

abbrev scopeBeforeCase3aLowIntegerCombined0925 :=
  afterHit scopeAfterThirdWingA17First0925 thirdWingA17SecondHit0925

abbrev scopeAfterCase3aLowIntegerCombined0925 :=
  afterHit scopeBeforeCase3aLowIntegerCombined0925 sharedSpineCase3aLowIntegerHit0925

theorem official_after_a17_second_and_case3a_low_integer_0925 :
    H3Exact ↔ Ends scopeAfterCase3aLowIntegerCombined0925 := by
  have h : Valid sharedSpineCase3aLowIntegerHit0925 := by
    intro a b c hs hit
    exact case3a_low_integer_grid_0925 hs hit
  exact official_after_third_wing_a17_second_ends_0925.trans
    ((all_iff_ends.symm.trans (afterHit_iff h)).trans all_iff_ends)

#print axioms official_after_a17_second_and_case3a_low_integer_0925

end RectangularH3.Backwards107

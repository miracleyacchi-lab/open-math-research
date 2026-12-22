import OfficialAfterThirdWingA16Fifth0828
import Case3aScope0848

namespace RectangularH3.Backwards107

abbrev scopeBeforeCase3a0848 := afterHit scopeAfterWingA16Fourth0828 thirdWingA16FifthHit0828
abbrev scopeAfterCase3aHigh0848 := afterHit scopeBeforeCase3a0848 sharedSpineCase3aHighHit0848

/-- Literal cut on the existing residual root. No import of the new geometry;
the verified grid statement for exactly this branch is its single proof input. -/
theorem official_case3a_high_reduce_0848 (supply : Valid sharedSpineCase3aHighHit0848) :
    H3Exact ↔ Ends scopeAfterCase3aHigh0848 :=
  official_after_third_wing_a16_fifth_ends_0828.trans
    ((all_iff_ends.symm.trans (afterHit_iff supply)).trans all_iff_ends)

#print axioms official_case3a_high_reduce_0848
end RectangularH3.Backwards107

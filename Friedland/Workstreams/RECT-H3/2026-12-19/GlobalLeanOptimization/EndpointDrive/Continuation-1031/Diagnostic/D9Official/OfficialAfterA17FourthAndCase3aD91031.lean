import OfficialAfterThirdWingA17Fourth1015
import Case3aD9Plateau1031

namespace RectangularH3.Backwards107

abbrev scopeAfterCase3aD9A17Fourth1031 :=
  afterHit scopeAfterThirdWingA17Fourth1015 case3aD9FixedRankHit1031

theorem official_after_a17_fourth_and_case3a_d9_1031 :
    H3Exact ↔ Ends scopeAfterCase3aD9A17Fourth1031 :=
  official_after_third_wing_a17_fourth_1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_d9_fixed_rank_1031)).trans all_iff_ends)

#print axioms official_after_a17_fourth_and_case3a_d9_1031
end RectangularH3.Backwards107

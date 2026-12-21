import OfficialAfterThirdWingA17FifthD9Transferred1031
import Case3aD7FixedRank1031

namespace RectangularH3.Backwards107

abbrev scopeAfterA17FifthD9AndD71104 :=
  afterHit scopeAfterThirdWingA17FifthD91031 case3aD7FixedRankHit1031

theorem official_after_a17_fifth_d9_and_d7_1104 :
    H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104 :=
  official_after_third_wing_a17_fifth_d9_1031.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_d7_fixed_rank_1031)).trans all_iff_ends)

#print axioms official_after_a17_fifth_d9_and_d7_1104
end RectangularH3.Backwards107

import OfficialAfterThirdWingA17Fourth1015
import OfficialAfterCase3aD9FixedRank1015

namespace RectangularH3.Backwards107

abbrev scopeAfterCase3aD9A17Fourth1015 :=
  afterHit scopeAfterThirdWingA17Fourth1015 case3aD9FixedRankHit1015

theorem official_after_a17_fourth_and_case3a_d9_1015 :
    H3Exact ↔ Ends scopeAfterCase3aD9A17Fourth1015 :=
  official_after_third_wing_a17_fourth_1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_d9_fixed_rank_1015)).trans all_iff_ends)

theorem case3a_d9_391_live_after_a17_fourth_1015 :
    scopeAfterThirdWingA17Fourth1015 13 40 391 ∧
    Cap scopeAfterThirdWingA17Fourth1015 13 40 391 ∧ case3aD9FixedRankHit1015 13 40 391 := by
  obtain ⟨hs,hc,h9⟩ := case3a_d9_fixed_rank_391_live_1015
  exact ⟨⟨hs,hc,fun ht => (by decide : (13:ℕ)≠17) ht.1⟩,
    fun hu hn => hc hu hn.1,h9⟩

#print axioms official_after_a17_fourth_and_case3a_d9_1015
#print axioms case3a_d9_391_live_after_a17_fourth_1015
end RectangularH3.Backwards107

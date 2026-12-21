import Case3aRemainingAfterD21015
import Case3aLowRoute
import Case3aD9Actual1015

namespace RectangularH3.Backwards107

/-- All same-rank points up to the genuine D9 endpoint. -/
def case3aD9FixedRankHit1015 (a b c : ℕ) : Prop :=
  a=13 ∧ b=40 ∧ c≤391 ∧ expected a b c=460

theorem valid_case3a_d9_fixed_rank_1015 : Valid case3aD9FixedRankHit1015 := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hc,hr⟩
  exact case3a_from_fixed_rank_endpoint hc hr Case3aD9.grid_13_40_391_1015

abbrev scopeAfterCase3aD9FixedRank1015 :=
  afterHit scopeAfterCase3aTwoOddA17Third1000 case3aD9FixedRankHit1015

theorem official_after_case3a_d9_fixed_rank_1015 : H3Exact ↔ Ends scopeAfterCase3aD9FixedRank1015 :=
  official_after_a17_third_and_case3a_two_odd_1000.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_d9_fixed_rank_1015)).trans all_iff_ends)

theorem case3a_d9_fixed_rank_391_live_1015 :
    scopeAfterCase3aTwoOddA17Third1000 13 40 391 ∧
    Cap scopeAfterCase3aTwoOddA17Third1000 13 40 391 ∧
    case3aD9FixedRankHit1015 13 40 391 := by
  have h := case3a_f789_live_after_d2_1015.2.2
  exact ⟨h.1,h.2,by unfold case3aD9FixedRankHit1015; decide +kernel⟩

#print axioms valid_case3a_d9_fixed_rank_1015
#print axioms official_after_case3a_d9_fixed_rank_1015
#print axioms case3a_d9_fixed_rank_391_live_1015

end RectangularH3.Backwards107

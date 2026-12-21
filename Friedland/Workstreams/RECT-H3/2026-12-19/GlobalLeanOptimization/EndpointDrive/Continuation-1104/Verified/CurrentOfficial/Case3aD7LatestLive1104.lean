import OfficialAfterA17FifthD9AndD71104
import Case3aD9LatestLive1031

namespace RectangularH3.Backwards107

private theorem previous_low_after_a17_fifth_1104 {b c : ℕ}
    (h : scopeAfterCase3aD9A17Fourth1031 13 b c ∧ Cap scopeAfterCase3aD9A17Fourth1031 13 b c) :
    scopeAfterThirdWingA17FifthD91031 13 b c ∧ Cap scopeAfterThirdWingA17FifthD91031 13 b c :=
  ⟨⟨h.1,h.2,fun u => (by decide : (13 : ℕ) ≠ 17) u.1⟩,fun hu hn => h.2 hu hn.1⟩

theorem case3a_d7_360_live_and_hit_after_a17_fifth_1104 :
    scopeAfterThirdWingA17FifthD91031 13 36 360 ∧
      Cap scopeAfterThirdWingA17FifthD91031 13 36 360 ∧
      case3aD7FixedRankHit1031 13 36 360 := by
  obtain ⟨hm,hc⟩ := previous_low_after_a17_fifth_1104 case3a_f78_live_after_d9_1031.1
  exact ⟨hm,hc,⟨rfl,rfl,le_rfl,(case3a_d7_rank_iff_1031 360).mpr ⟨by decide,le_rfl⟩⟩⟩

theorem case3a_d7_360_excluded_1104 : ¬ scopeAfterA17FifthD9AndD71104 13 36 360 :=
  fun h => h.2.2 case3a_d7_360_live_and_hit_after_a17_fifth_1104.2.2

theorem case3a_d8_375_still_live_after_d7_1104 :
    scopeAfterA17FifthD9AndD71104 13 38 375 ∧ Cap scopeAfterA17FifthD9AndD71104 13 38 375 := by
  obtain ⟨hm,hc⟩ := previous_low_after_a17_fifth_1104 case3a_f78_live_after_d9_1031.2
  exact ⟨⟨hm,hc,fun h => (by decide : (38 : ℕ) ≠ 36) h.2.1⟩,fun hu hn => hc hu hn.1⟩

#print axioms case3a_d7_360_live_and_hit_after_a17_fifth_1104
#print axioms case3a_d7_360_excluded_1104
#print axioms case3a_d8_375_still_live_after_d7_1104
end RectangularH3.Backwards107

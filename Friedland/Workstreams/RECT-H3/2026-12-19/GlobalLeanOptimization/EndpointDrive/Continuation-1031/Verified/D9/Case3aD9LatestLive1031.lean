import OfficialAfterA17FourthAndCase3aD91031
import Case3aRemainingAfterD21015

namespace RectangularH3.Backwards107

theorem case3a_d9_391_live_after_a17_fourth_1031 :
    scopeAfterThirdWingA17Fourth1015 13 40 391 ∧
    Cap scopeAfterThirdWingA17Fourth1015 13 40 391 ∧ case3aD9FixedRankHit1031 13 40 391 := by
  obtain ⟨hs,hc⟩ := case3a_f789_live_after_d2_1015.2.2
  exact ⟨⟨hs,hc,fun ht => (by decide : (13:ℕ)≠17) ht.1⟩,
    fun hu hn => hc hu hn.1,case3a_d9_hit_of_384_le_le_391_1031 (by decide) (by decide)⟩

theorem case3a_d9_391_excluded_1031 : ¬ scopeAfterCase3aD9A17Fourth1031 13 40 391 :=
  fun h => h.2.2 case3a_d9_391_live_after_a17_fourth_1031.2.2

private theorem case3a_preserve_low_after_d9_1031 {b c : ℕ} (hb : b ≠ 40)
    (old : scopeAfterCase3aTwoOddA17Third1000 13 b c ∧
      Cap scopeAfterCase3aTwoOddA17Third1000 13 b c) :
    scopeAfterCase3aD9A17Fourth1031 13 b c ∧ Cap scopeAfterCase3aD9A17Fourth1031 13 b c := by
  have hs : scopeAfterThirdWingA17Fourth1015 13 b c :=
    ⟨old.1, old.2, fun h => (by decide : (13:ℕ) ≠ 17) h.1⟩
  have hc : Cap scopeAfterThirdWingA17Fourth1015 13 b c := fun hu hn => old.2 hu hn.1
  exact ⟨⟨hs,hc,fun h => hb h.2.1⟩,fun hu hn => hc hu hn.1⟩

theorem case3a_f78_live_after_d9_1031 :
    (scopeAfterCase3aD9A17Fourth1031 13 36 360 ∧ Cap scopeAfterCase3aD9A17Fourth1031 13 36 360) ∧
    (scopeAfterCase3aD9A17Fourth1031 13 38 375 ∧ Cap scopeAfterCase3aD9A17Fourth1031 13 38 375) :=
  ⟨case3a_preserve_low_after_d9_1031 (by decide) case3a_f789_live_after_d2_1015.1,
    case3a_preserve_low_after_d9_1031 (by decide) case3a_f789_live_after_d2_1015.2.1⟩

#print axioms case3a_d9_391_live_after_a17_fourth_1031
#print axioms case3a_d9_391_excluded_1031
#print axioms case3a_f78_live_after_d9_1031
end RectangularH3.Backwards107

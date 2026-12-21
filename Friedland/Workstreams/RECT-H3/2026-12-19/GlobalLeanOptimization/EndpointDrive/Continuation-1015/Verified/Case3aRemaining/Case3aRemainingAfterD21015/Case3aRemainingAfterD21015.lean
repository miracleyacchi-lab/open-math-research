import Case3aRemainingAfterA170959
import OfficialAfterA17ThirdAndCase3aTwoOdd1000

namespace RectangularH3.Backwards107

private theorem preserve_endpoint_outside_d2 {a b c : ℕ}
    (hd : deficit a b c ≠ L a b + 2)
    (old : scopeAfterThirdWingA17Third0959 a b c ∧
      Cap scopeAfterThirdWingA17Third0959 a b c) :
    scopeAfterCase3aTwoOddA17Third1000 a b c ∧
      Cap scopeAfterCase3aTwoOddA17Third1000 a b c :=
  ⟨⟨old.1,old.2,fun h => hd h.2.1⟩,fun hu hs => old.2 hu hs.1⟩

theorem case3a_f789_live_after_d2_1015 :
    (scopeAfterCase3aTwoOddA17Third1000 13 36 360 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 13 36 360) ∧
    (scopeAfterCase3aTwoOddA17Third1000 13 38 375 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 13 38 375) ∧
    (scopeAfterCase3aTwoOddA17Third1000 13 40 391 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 13 40 391) := by
  obtain ⟨h7,h8,h9⟩ := case3a_f789_live_after_a17_third_0959
  exact ⟨preserve_endpoint_outside_d2 (by decide) h7,
    preserve_endpoint_outside_d2 (by decide) h8,
    preserve_endpoint_outside_d2 (by decide) h9⟩

#print axioms case3a_f789_live_after_d2_1015
end RectangularH3.Backwards107

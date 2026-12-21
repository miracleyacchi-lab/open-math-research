import OfficialAfterCase3aTwoInteger0941
import OfficialAfterA17SecondLowAndHighInteger0941

namespace RectangularH3.Backwards107

abbrev scopeAfterCase3aTwoAndHighInteger0941 :=
  afterHit scopeAfterCase3aTwoInteger0941 sharedSpineCase3aHighIntegerHit0941

theorem official_after_case3a_two_and_high_integer_0941 :
    H3Exact ↔ Ends scopeAfterCase3aTwoAndHighInteger0941 :=
  official_after_case3a_two_integer_0941.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_integer_0941)).trans all_iff_ends)

theorem case3a_high_integer_13_44_421_live_after_two0941 :
    scopeAfterCase3aTwoInteger0941 13 44 421 ∧
      Cap scopeAfterCase3aTwoInteger0941 13 44 421 ∧ GridSpan 13 44 421 506 := by
  obtain ⟨hp, hc, _, hi, hg⟩ := case3a_high_integer_13_44_421_live0941
  have hn : ¬ sharedSpineCase3aTwoIntegerHit0941 13 44 421 := by
    intro ht
    have hlo := hi.1.2.1
    have htwo := ht.2.1
    omega
  exact ⟨⟨hp, hc, hn⟩, fun hu hs => hc hu hs.1, hg⟩

#print axioms official_after_case3a_two_and_high_integer_0941
#print axioms case3a_high_integer_13_44_421_live_after_two0941
end RectangularH3.Backwards107

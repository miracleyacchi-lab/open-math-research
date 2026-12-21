import OfficialAfterA17SecondAndCase3aLowInteger0925
import Case3aTwoInteger0941

namespace RectangularH3.Backwards107

abbrev scopeAfterCase3aTwoInteger0941 :=
  afterHit scopeAfterCase3aLowIntegerCombined0925 sharedSpineCase3aTwoIntegerHit0941

theorem official_after_case3a_two_integer_0941 :
    H3Exact ↔ Ends scopeAfterCase3aTwoInteger0941 := by
  have h : Valid sharedSpineCase3aTwoIntegerHit0941 := by
    intro a b c hs hit
    exact case3a_two_integer_grid_0941 hs hit
  exact official_after_a17_second_and_case3a_low_integer_0925.trans
    ((all_iff_ends.symm.trans (afterHit_iff h)).trans all_iff_ends)

theorem case3a_two_not_previous_low_hit_0941 {a b c : ℕ}
    (h : sharedSpineCase3aTwoIntegerHit0941 a b c) :
    ¬ sharedSpineCase3aLowIntegerHit0925 a b c := by
  intro old
  have hf := h.2.1
  have hlo := old.2.1
  omega

#print axioms official_after_case3a_two_integer_0941
#print axioms case3a_two_not_previous_low_hit_0941

end RectangularH3.Backwards107

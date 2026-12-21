import OfficialAfterA17SecondAndCase3aLowInteger0925
import Case3aValidMinimum0925

namespace RectangularH3.Backwards107

/-- Preserve the accepted A17 and low-deficit exclusions while cutting only
the independently certified high Case 3a hit. -/
theorem official_after_a17_low_and_case3a_high_0941 :
    H3Exact ↔ Ends (afterHit scopeAfterCase3aLowIntegerCombined0925 sharedSpineCase3aHighHit0848) :=
  official_after_a17_second_and_case3a_low_integer_0925.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_split_minimum_0925)).trans all_iff_ends)

#print axioms official_after_a17_low_and_case3a_high_0941

end RectangularH3.Backwards107

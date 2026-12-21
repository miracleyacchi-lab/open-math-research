import Case3aValidMinimum0925

namespace RectangularH3.Backwards107

/-- An actual high Case 3a cut on the accepted finite-negative-387 root.
The later official cuts are not assumed here. -/
theorem official_after_finite387_and_case3a_high_0941 :
    H3Exact ↔ Ends (afterHit (afterHit full finiteNegative387HitNext) sharedSpineCase3aHighHit0848) :=
  official_after_finite_negative_387_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_split_minimum_0925)).trans all_iff_ends)

#print axioms official_after_finite387_and_case3a_high_0941

end RectangularH3.Backwards107

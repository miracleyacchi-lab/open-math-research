import OfficialAfterA17FifthD9AndD71104
import HigherWideSqrtScope1828

namespace RectangularH3.Backwards107

theorem valid_higher_wide_sqrt_1828 : Valid higherWideSqrtHit1828 :=
  fun hs hh => higher_wide_sqrt_hit_grid1828 hs hh

abbrev scopeAfterHigherWideSqrt1828 := afterHit scopeAfterA17FifthD9AndD71104 higherWideSqrtHit1828

theorem official_after_higher_wide_sqrt_1828 : H3Exact ↔ Ends scopeAfterHigherWideSqrt1828 :=
  official_after_a17_fifth_d9_and_d7_1104.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_higher_wide_sqrt_1828)).trans all_iff_ends)

#print axioms valid_higher_wide_sqrt_1828
#print axioms official_after_higher_wide_sqrt_1828
end RectangularH3.Backwards107

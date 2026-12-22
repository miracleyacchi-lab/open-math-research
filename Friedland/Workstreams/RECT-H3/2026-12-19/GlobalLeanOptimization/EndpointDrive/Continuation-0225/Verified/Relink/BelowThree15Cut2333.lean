import Odd5AfterBelowTwoCut2253
import BelowThree15ValidSplit0225

namespace RectangularH3.Backwards107

abbrev scopeAfterBelowThree15_2333 := afterHit scopeAfterOdd5ShortShift2253 belowThree15Hit2333

theorem official_after_below_three15_2333 :
    H3Exact ↔ Ends scopeAfterBelowThree15_2333 :=
  official_after_odd5_short_shift2253.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_below_three15_2333)).trans all_iff_ends)

#print axioms official_after_below_three15_2333
#check official_after_below_three15_2333
end RectangularH3.Backwards107

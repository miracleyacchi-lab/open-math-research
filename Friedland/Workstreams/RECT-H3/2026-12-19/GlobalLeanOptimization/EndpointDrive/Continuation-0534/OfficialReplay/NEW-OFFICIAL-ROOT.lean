import EvenFiveCutP310450
import FiveGapTwoOddValid0534
namespace RectangularH3.Backwards107
def scopeAfterGapTwoOdd0534 : Scope :=
  afterHit scopeAfterEvenFiveBottom0450 fiveGapTwoOddHit0534

theorem official_after_gap_two_odd_0534 : H3Exact ↔ Ends scopeAfterGapTwoOdd0534 :=
  official_after_even_five_bottom_0450.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_five_gap_two_odd0534)).trans all_iff_ends)
#print axioms official_after_gap_two_odd_0534
end RectangularH3.Backwards107

import OddFiveCutP300411
import FiveBottomEvenValid0411
namespace RectangularH3.Backwards107
def scopeAfterEvenFiveBottom0450 : Scope :=
  afterHit scopeAfterOddFiveBottom0411 fiveBottomEvenHit0411

theorem official_after_even_five_bottom_0450 :
    H3Exact ↔ Ends scopeAfterEvenFiveBottom0450 :=
  official_after_odd_five_bottom_0411.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_five_bottom_even0411)).trans all_iff_ends)
#print axioms official_after_even_five_bottom_0450
end RectangularH3.Backwards107

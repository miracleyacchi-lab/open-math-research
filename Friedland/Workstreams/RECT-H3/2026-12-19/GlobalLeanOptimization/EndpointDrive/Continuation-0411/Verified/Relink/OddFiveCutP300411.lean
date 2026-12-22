import GroupedShiftCutP290411
import FiveBottomOddValid0411
namespace RectangularH3.Backwards107
def scopeAfterOddFiveBottom0411 : Scope :=
  afterHit scopeAfterGroupedShift0411 fiveBottomOddHit0411

theorem official_after_odd_five_bottom_0411 :
    H3Exact ↔ Ends scopeAfterOddFiveBottom0411 :=
  official_after_grouped_shift_0411.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_five_bottom_odd0411)).trans all_iff_ends)
#print axioms official_after_odd_five_bottom_0411
end RectangularH3.Backwards107

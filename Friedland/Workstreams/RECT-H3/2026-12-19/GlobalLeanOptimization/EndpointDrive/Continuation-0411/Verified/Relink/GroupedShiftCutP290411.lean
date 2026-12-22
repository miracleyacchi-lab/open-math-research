import ActiveShiftCutP280338
import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
def scopeAfterGroupedShift0411 : Scope :=
  afterHit scopeAfterActiveShift0338 activeGroupedHit0411

theorem official_after_grouped_shift_0411 :
    H3Exact ↔ Ends scopeAfterGroupedShift0411 :=
  official_after_active_shift_0338.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_active_grouped0411)).trans all_iff_ends)
#print axioms official_after_grouped_shift_0411
end RectangularH3.Backwards107

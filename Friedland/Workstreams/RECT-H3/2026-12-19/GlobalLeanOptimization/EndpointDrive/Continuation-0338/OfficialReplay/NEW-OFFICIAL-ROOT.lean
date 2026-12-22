import CyclicShiftCutP270338
import EarlyActiveGate0338
namespace RectangularH3.Backwards107
def scopeAfterActiveShift0338 : Scope :=
  afterHit scopeAfterCyclicShift0338 activePermutationHit0338

theorem official_after_active_shift_0338 :
    H3Exact ↔ Ends scopeAfterActiveShift0338 :=
  official_after_cyclic_shift_0338.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_active_permutation0338)).trans all_iff_ends)
#print axioms official_after_active_shift_0338
end RectangularH3.Backwards107

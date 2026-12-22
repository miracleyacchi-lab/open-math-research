import Noncyclic7914CutP260258
import CyclicShiftNativeGate0338
namespace RectangularH3.Backwards107

def scopeAfterCyclicShift0338 : Scope :=
  afterHit scopeAfterNoncyclic79140258 cyclicShiftNativeHit0338

theorem official_after_cyclic_shift_0338 :
    H3Exact ↔ Ends scopeAfterCyclicShift0338 :=
  official_after_noncyclic7914_0258.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_cyclic_shift_native0338)).trans all_iff_ends)
#print axioms official_after_cyclic_shift_0338
end RectangularH3.Backwards107

import FourS1CutP390933
import FiveS1Valid1015
namespace RectangularH3.Backwards107
def scopeAfterFiveFirstExcess1015 : Scope := afterHit scopeAfterFourFirstExcess0933 fiveFirstExcessHit1015
theorem official_after_five_first_excess1015 : H3Exact ↔ Ends scopeAfterFiveFirstExcess1015 :=
  official_after_four_first_excess0933.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_five_first_excess1015)).trans all_iff_ends)
#print axioms official_after_five_first_excess1015
end RectangularH3.Backwards107

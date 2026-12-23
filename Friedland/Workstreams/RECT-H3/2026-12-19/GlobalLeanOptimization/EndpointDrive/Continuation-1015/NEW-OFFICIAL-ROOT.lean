import FourS1ShortCutP411015
import GeneralS1Valid1015
namespace RectangularH3.Backwards107
def scopeAfterGeneralFirstExcess1015 : Scope := afterHit scopeAfterFourFirstExcessShort1015 generalFirstExcessHit1015
theorem official_after_general_first_excess1015 : H3Exact ↔ Ends scopeAfterGeneralFirstExcess1015 :=
  official_after_four_first_excess_short1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_general_first_excess1015)).trans all_iff_ends)
#print axioms official_after_general_first_excess1015
end RectangularH3.Backwards107

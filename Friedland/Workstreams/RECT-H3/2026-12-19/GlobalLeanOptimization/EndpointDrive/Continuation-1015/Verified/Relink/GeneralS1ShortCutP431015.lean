import GeneralS1CutP421015
import GeneralS1ShortValid1015
namespace RectangularH3.Backwards107
def scopeAfterGeneralFirstExcessShort1015 : Scope := afterHit scopeAfterGeneralFirstExcess1015 generalFirstExcessShortHit1015
theorem official_after_general_first_excess_short1015 : H3Exact ↔ Ends scopeAfterGeneralFirstExcessShort1015 :=
  official_after_general_first_excess1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_general_first_excess_short1015)).trans all_iff_ends)
#print axioms official_after_general_first_excess_short1015
end RectangularH3.Backwards107

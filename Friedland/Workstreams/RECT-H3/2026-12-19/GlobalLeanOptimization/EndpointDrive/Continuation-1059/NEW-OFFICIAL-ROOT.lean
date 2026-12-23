import GeneralS1ShortCutP431015
import FirstDeficitFullCapacity1059
namespace RectangularH3.Backwards107
def scopeAfterFirstDeficitAll1059 : Scope := afterHit scopeAfterGeneralFirstExcessShort1015 generalFirstExcessAllHit1059
theorem official_after_first_deficit_all1059 : H3Exact ↔ Ends scopeAfterFirstDeficitAll1059 :=
  official_after_general_first_excess_short1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_general_first_excess_all1059)).trans all_iff_ends)
#print axioms official_after_first_deficit_all1059
end RectangularH3.Backwards107

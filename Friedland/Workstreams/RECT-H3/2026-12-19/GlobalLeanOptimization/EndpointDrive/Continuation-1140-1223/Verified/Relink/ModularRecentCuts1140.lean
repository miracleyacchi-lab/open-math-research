module
public import ModularRecentGroup051140
public section
namespace RectangularH3.Backwards107
-- Four earlier first-excess witnesses are supplied by the later general proof.
-- No re-registration of their superseded specialized geometric values.
theorem modular_valid_four_first_excess1140 : Valid fourFirstExcessHit0933 := by
  intro a b c hs h
  exact valid_general_first_excess_all1059 hs h.2.2
theorem modular_valid_five_first_excess1140 : Valid fiveFirstExcessHit1015 := by
  intro a b c hs h
  exact valid_general_first_excess_all1059 hs h.2.2
theorem modular_valid_four_first_excess_short1140 : Valid fourFirstExcessShortHit1015 := by
  intro a b c hs h
  exact valid_general_first_excess_all1059 hs h.2.2.2
theorem modular_valid_general_first_excess1140 : Valid generalFirstExcessHit1015 := by
  intro a b c hs h
  exact valid_general_first_excess_all1059 hs h.2.2
theorem modular_recent_all_cut1140 (P : Scope) :
    Ends P ↔ Ends (afterHit (afterHit (afterHit P generalFirstExcessAllHit1059) balancedVariableHit1059) five510Hit1059) :=
  (((all_iff_ends.symm.trans (afterHit_iff valid_general_first_excess_all1059)).trans
    (afterHit_iff valid_balanced_variable1059)).trans (afterHit_iff valid_five510_1059)).trans all_iff_ends
#print axioms modular_valid_four_first_excess1140
#print axioms modular_valid_five_first_excess1140
#print axioms modular_valid_four_first_excess_short1140
#print axioms modular_valid_general_first_excess1140
#print axioms modular_recent_all_cut1140
end RectangularH3.Backwards107

module
public import ModularFirstExcessValid1059
public section
namespace RectangularH3.Backwards107
theorem modular_first_excess_cut1059 (P : Scope) :
    Ends P ↔ Ends (afterHit P generalFirstExcessShortHit1015) :=
  (all_iff_ends.symm.trans (afterHit_iff valid_general_first_excess_short1015)).trans all_iff_ends
#print axioms modular_first_excess_cut1059
end RectangularH3.Backwards107

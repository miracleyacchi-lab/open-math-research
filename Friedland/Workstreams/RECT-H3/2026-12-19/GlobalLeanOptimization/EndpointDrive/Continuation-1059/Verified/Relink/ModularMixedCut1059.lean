module
public import ModularMixedGroup061059
public section
namespace RectangularH3.Backwards107
theorem modular_mixed_cut1059 (P : Scope) :
    Ends P ↔ Ends (afterHit P mixedShortHit0853) :=
  (all_iff_ends.symm.trans (afterHit_iff valid_mixed_short1015)).trans all_iff_ends
#print axioms modular_mixed_cut1059
end RectangularH3.Backwards107

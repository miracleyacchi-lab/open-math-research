module
public import ModularCase3aGroup061140
public section
namespace RectangularH3.Backwards107
theorem modular_case3a_high_cut1140 (P : Scope) :
    Ends P ↔ Ends (afterHit P sharedSpineCase3aHighHit0848) :=
  (all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_split_minimum_0925)).trans all_iff_ends
theorem modular_official_mixed_case3a1140 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit full generalFirstExcessShortHit1015) mixedShortHit0853) sharedSpineCase3aHighHit0848) :=
  modular_official_mixed1059.trans (modular_case3a_high_cut1140 (afterHit (afterHit full generalFirstExcessShortHit1015) mixedShortHit0853))
#print axioms modular_case3a_high_cut1140
#print axioms modular_official_mixed_case3a1140
end RectangularH3.Backwards107

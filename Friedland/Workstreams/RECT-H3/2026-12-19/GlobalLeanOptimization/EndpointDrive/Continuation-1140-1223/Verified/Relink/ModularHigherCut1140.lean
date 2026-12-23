module
public import ModularHigherGroup021140
public section
namespace RectangularH3.Backwards107
theorem modular_higher_wide_cut1140 (P : Scope) :
    Ends P ↔ Ends (afterHit P higherWideSqrtHit1828) :=
  (all_iff_ends.symm.trans (afterHit_iff valid_higher_wide_sqrt_1828)).trans all_iff_ends
theorem modular_higher_static_cut1140 (P : Scope) :
    Ends P ↔ Ends (afterHit P higherStaticBudgetHit2018) :=
  (all_iff_ends.symm.trans (afterHit_iff valid_higher_static_budget_2018)).trans all_iff_ends
theorem modular_official_mixed_case3a_higher1140 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit full generalFirstExcessShortHit1015) mixedShortHit0853) sharedSpineCase3aHighHit0848) higherWideSqrtHit1828) higherStaticBudgetHit2018) :=
  modular_official_mixed_case3a1140.trans
    ((modular_higher_wide_cut1140 _).trans (modular_higher_static_cut1140 _))
#print axioms modular_higher_wide_cut1140
#print axioms modular_higher_static_cut1140
#print axioms modular_official_mixed_case3a_higher1140
end RectangularH3.Backwards107

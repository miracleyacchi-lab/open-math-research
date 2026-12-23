module
public import ModularP49NewGroup001140
public section
namespace RectangularH3.Backwards107
theorem modular_p49_mixed_official_of_remaining_valids1140
    (hv : ∀ H ∈ p47UnportedValidList1140, Valid H) :
    H3Exact ↔ Ends (afterHit scopeAfterFourB9C151140 mixedShortHit0853) := by
  have ha : ∀ H ∈ p47ActualCutList1059, Valid H := by
    intro H hH
    have hs := splitHitFlags_mem1140 p47ActualCutList1059 p47PortFlags1140 hH
    rw [p47_exact_Valid_split1140] at hs
    rcases hs with hp | hu
    · exact @p47_ported_valids1140 H hp
    · exact @hv H hu
  have hroot : H3Exact ↔ Ends scopeAfterFive5101059 := by
    rw [p47_scope_exact_fold1059]
    exact official_iff_ends.trans (foldEnds_of_valids1140 p47ActualCutList1059 full ha)
  have h48 : H3Exact ↔ Ends scopeAfterBalancedExact1140 :=
    hroot.trans ((all_iff_ends.symm.trans (afterHit_iff valid_balanced_exact1140)).trans all_iff_ends)
  have h49 : H3Exact ↔ Ends scopeAfterFourB9C151140 :=
    h48.trans ((all_iff_ends.symm.trans (afterHit_iff valid_four_b9_c15_multirow1059)).trans all_iff_ends)
  exact h49.trans (modular_mixed_cut1059 scopeAfterFourB9C151140)
#print axioms modular_p49_mixed_official_of_remaining_valids1140
end RectangularH3.Backwards107

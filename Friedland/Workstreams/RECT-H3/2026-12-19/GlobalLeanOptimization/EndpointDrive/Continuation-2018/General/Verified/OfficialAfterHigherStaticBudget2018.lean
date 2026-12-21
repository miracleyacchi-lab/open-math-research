import OfficialAfterHigherAndCase3aHigh1920

namespace RectangularH3.Backwards107

/-- Width-independent exact arithmetic gate for the verified original t=0
actual-core construction. This does not assume the wide sqrt recipe, its
width bound, or one fixed choice of k. -/
def higherStaticBudgetHit2018 (a b c : Nat) : Prop :=
  ∃ k n B : Nat, k=3+n ∧ k+B=b ∧ 3+2*n<a ∧ k≤B/3 ∧
    (a-1)*k ≤ (a-(3+2*n))*(B/3) ∧
    2*B ≤ deficit a b c ∧ deficit a b c ≤ 3*B ∧
    2*k+deficit a b c < 2*L a b ∧
    L a b < deficit a b c ∧ deficit a b c ≤ 2*L a b ∧ deficit a b c < c ∧
    (let Lq : ℚ := L a b
     let f : ℚ := (deficit a b c - L a b : ℕ)
     (1+f/Lq)*(1/(1-Lq/c)+f/Lq) ≤ (k:ℚ)*(f/Lq))

theorem valid_higher_static_budget_2018 : Valid higherStaticBudgetHit2018 := by
  rintro a b c hs ⟨k,n,B,hka,hbB,hp,hkT,hCap,hE2,hE3,hRoom,hEpos,hEbound,hEc,hOpp⟩
  exact LowDeficit.higher_actual_t0_grid1759 hs hka hbB hp hkT hCap hE2 hE3
    hRoom hEpos hEbound hEc hOpp

abbrev scopeBeforeHigherStaticBudget2018 :=
  afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848

abbrev scopeAfterHigherStaticBudget2018 :=
  afterHit scopeBeforeHigherStaticBudget2018 higherStaticBudgetHit2018

theorem official_after_higher_static_budget_2018 :
    H3Exact ↔ Ends scopeAfterHigherStaticBudget2018 :=
  official_after_higher_and_case3a_high_1920.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_higher_static_budget_2018)).trans all_iff_ends)

#print axioms valid_higher_static_budget_2018
#print axioms official_after_higher_static_budget_2018
end RectangularH3.Backwards107

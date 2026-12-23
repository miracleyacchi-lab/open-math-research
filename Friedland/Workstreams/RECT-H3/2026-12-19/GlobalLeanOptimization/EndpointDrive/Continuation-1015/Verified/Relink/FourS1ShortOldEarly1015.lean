import FirstAxis447CutPureRoster1858
import FourS1ShortPrefix1015
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem four_6_13_old_early1015 :
    Strict 4 6 13 ∧ scopeAfterAdaptiveBalanced2258 4 6 13 ∧
      Cap scopeAfterAdaptiveBalanced2258 4 6 13 := by
  obtain ⟨hs,h0,_⟩ := four_6_13_point1104_live1015
  have hr : expected 4 6 13 = 15 := by decide +kernel
  have hcap (P : Scope) : Cap P 4 6 13 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 4 6 13 := by
    intro h
    exact (by decide : ¬ 350 ≤ 6) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 4 6 13 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 4 6 13 := by
    rintro ⟨k,n,B,hk,hkb,hn,hkB,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 4 6 13 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 4 6 13 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 4 6 13 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 4 6 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  have h46 : ¬ d8PaperHit2232 4 6 13 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 4 6 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  refine ⟨hs,?_,hcap _⟩
  refine ⟨?_,hcap _,h47⟩
  refine ⟨?_,hcap _,h46⟩
  refine ⟨?_,hcap _,h45⟩
  refine ⟨?_,hcap _,h44⟩
  refine ⟨?_,hcap _,h43⟩
  refine ⟨?_,hcap _,h42⟩
  refine ⟨?_,hcap _,h41⟩
  refine ⟨?_,hcap _,h40⟩
  exact ⟨h0,hcap _,h39⟩

#print axioms four_6_13_old_early1015
end RectangularH3.Backwards107

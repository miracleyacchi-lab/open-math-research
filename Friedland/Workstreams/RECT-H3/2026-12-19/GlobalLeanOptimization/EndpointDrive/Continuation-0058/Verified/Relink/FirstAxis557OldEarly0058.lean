import FirstAxis447CutPureRoster1858
import FirstAxis5571104Live2253
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_557_old_early0058 :
    Strict 5 5 7 ∧ scopeAfterAdaptiveBalanced2258 5 5 7 ∧
      Cap scopeAfterAdaptiveBalanced2258 5 5 7 := by
  obtain ⟨hs,h0,_⟩ := first_axis_557_point1104_live2253
  have hr : expected 5 5 7 = 12 := by decide +kernel
  have hcap (P : Scope) : Cap P 5 5 7 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 5 5 7 := by
    intro h
    exact (by decide : ¬ 350 ≤ 5) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 5 5 7 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 5 5 7 := by
    rintro ⟨k,n,B,hk,hB,_,hsmall,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 5 5 7 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 5 5 7 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 5 5 7 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 5 5 7 := by
    intro h
    exact (by decide : ¬ 25 ≤ 5) h.1
  have h46 : ¬ d8PaperHit2232 5 5 7 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 5 5 7 := by
    intro h
    exact (by decide : ¬ 25 ≤ 5) h.1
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

#print axioms first_axis_557_old_early0058
end RectangularH3.Backwards107

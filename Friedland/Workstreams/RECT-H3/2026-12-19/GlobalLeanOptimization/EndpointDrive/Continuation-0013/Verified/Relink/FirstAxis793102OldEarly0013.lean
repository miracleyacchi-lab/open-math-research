import FirstAxis447CutPureRoster1858
import FirstAxis7931021104Live2253
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_793102_old_early0013 :
    Strict 7 93 102 ∧ scopeAfterAdaptiveBalanced2258 7 93 102 ∧
      Cap scopeAfterAdaptiveBalanced2258 7 93 102 := by
  obtain ⟨hs,h0,_⟩ := first_axis_793102_point1104_live2253
  have hr : expected 7 93 102 = 333 := by decide +kernel
  have hcap (P : Scope) : Cap P 7 93 102 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 7 93 102 := by
    intro h
    exact (by decide : ¬ 350 ≤ 93) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 7 93 102 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 7 93 102 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,hbound,_,_⟩
    norm_num [deficit,hr,L] at hbound
  have h42 : ¬ wingA17Next5Hit2018 7 93 102 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 7 93 102 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 7 93 102 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 7 93 102 := by
    intro h
    exact (by decide : ¬ 25 ≤ 7) h.1
  have h46 : ¬ d8PaperHit2232 7 93 102 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 7 93 102 := by
    intro h
    exact (by decide : ¬ 25 ≤ 7) h.1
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

#print axioms first_axis_793102_old_early0013
end RectangularH3.Backwards107

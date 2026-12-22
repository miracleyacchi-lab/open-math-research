import FirstAxis447CutPureRoster1858
import FirstAxis72736P1104Live0338
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_seven_27_36_old_early0338 :
    Strict 7 27 36 ∧ scopeAfterAdaptiveBalanced2258 7 27 36 ∧
      Cap scopeAfterAdaptiveBalanced2258 7 27 36 := by
  obtain ⟨hs,h0,_⟩ := first_axis_seven_27_36_point1104_live0338
  have hr : expected 7 27 36 = 101 := by decide +kernel
  have hcap (P : Scope) : Cap P 7 27 36 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 7 27 36 := by
    intro h
    exact (by decide : ¬ 350 ≤ 27) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 7 27 36 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 7 27 36 := by
    rintro ⟨k,n,B,hk,_,hn,_,_,_,_,hbound,_,_,_,_⟩
    norm_num [deficit,hr,L] at hbound
    omega
  have h42 : ¬ wingA17Next5Hit2018 7 27 36 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 7 27 36 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 7 27 36 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 7 27 36 := by
    intro h
    exact (by decide : ¬ 25 ≤ 7) h.1
  have h46 : ¬ d8PaperHit2232 7 27 36 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 7 27 36 := by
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

#print axioms first_axis_seven_27_36_old_early0338
end RectangularH3.Backwards107

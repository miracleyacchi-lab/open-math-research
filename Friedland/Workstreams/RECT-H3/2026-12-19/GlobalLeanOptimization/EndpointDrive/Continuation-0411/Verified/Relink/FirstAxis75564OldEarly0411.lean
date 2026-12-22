import FirstAxis447CutPureRoster1858
import FirstAxis75564P1104Live0411
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem seven_55_64_old_early0411 :
    Strict 7 55 64 ∧ scopeAfterAdaptiveBalanced2258 7 55 64 ∧
      Cap scopeAfterAdaptiveBalanced2258 7 55 64 := by
  obtain ⟨hs,h0,_⟩ := seven_55_64_point1104_live0411
  have hr : expected 7 55 64 = 199 := by decide +kernel
  have hcap (P : Scope) : Cap P 7 55 64 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 7 55 64 := by
    intro h
    exact (by decide : ¬ 350 ≤ 55) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 7 55 64 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 7 55 64 := by
    rintro ⟨k,n,B,hk,_,hn,_,_,_,_,hbound,_,_,_,_⟩
    norm_num [deficit,hr,L] at hbound
    omega
  have h42 : ¬ wingA17Next5Hit2018 7 55 64 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 7 55 64 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 7 55 64 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 7 55 64 := by
    intro h
    exact (by decide : ¬ 25 ≤ 7) h.1
  have h46 : ¬ d8PaperHit2232 7 55 64 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 7 55 64 := by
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

#print axioms seven_55_64_old_early0411
end RectangularH3.Backwards107

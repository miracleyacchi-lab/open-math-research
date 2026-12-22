import ThirdG9WideBudgetNativeResidual1818
import FirstAxis4471104Live1858

namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_447_p37_live1858 :
    Strict 4 4 7 ∧ scopeAfterG29D2425660203 4 4 7 ∧
      Cap scopeAfterG29D2425660203 4 4 7 := by
  obtain ⟨hs,h0,_⟩ := first_axis_447_point1104_live1858
  have hr : expected 4 4 7 = 9 := by decide +kernel
  have hcap (P : Scope) : Cap P 4 4 7 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 4 4 7 := by
    intro h
    exact (by decide : ¬ 350 ≤ 4) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 4 4 7 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 4 4 7 := by
    rintro ⟨k,n,B,hk,hB,_,hsmall,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 4 4 7 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 4 4 7 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 4 4 7 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 4 4 7 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  have h46 : ¬ d8PaperHit2232 4 4 7 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 4 4 7 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  have h48 : ¬ secondActualHit2258 4 4 7 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 4 4 7 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 4 4 7 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 4 4 7 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,_,t,u,ht,he,ha,hm,_,_,hrank⟩ |
      ⟨_,h4,_⟩ | ⟨_,h4,_⟩) <;> norm_num at *
    have hz : u = 0 := by omega
    subst u
    omega
  have h52 : ¬ mixedPencilActualHit2342 4 4 7 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,he,ha,hm,_,_,hrank⟩ |
      ⟨_,_,h4,_⟩ | ⟨_,_,h4,_⟩) <;> norm_num [L] at *
    omega
  have h53 : ¬ d2Literal458Hit2342 4 4 7 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 4 4 7 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 4 4 7 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 4 4 7 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 4 4 7 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 4 4 7 := by unfold fixedD242566Hit0203; decide +kernel
  refine ⟨hs,?_,hcap _⟩
  refine ⟨?_,hcap _,h58⟩
  refine ⟨?_,hcap _,h57⟩
  refine ⟨?_,hcap _,h56⟩
  refine ⟨?_,hcap _,h55⟩
  refine ⟨?_,hcap _,h54⟩
  refine ⟨?_,hcap _,h53⟩
  refine ⟨?_,hcap _,h52⟩
  refine ⟨?_,hcap _,h51⟩
  refine ⟨?_,hcap _,h50⟩
  refine ⟨?_,hcap _,h49⟩
  refine ⟨?_,hcap _,h48⟩
  refine ⟨?_,hcap _,h47⟩
  refine ⟨?_,hcap _,h46⟩
  refine ⟨?_,hcap _,h45⟩
  refine ⟨?_,hcap _,h44⟩
  refine ⟨?_,hcap _,h43⟩
  refine ⟨?_,hcap _,h42⟩
  refine ⟨?_,hcap _,h41⟩
  refine ⟨?_,hcap _,h40⟩
  exact ⟨h0,hcap _,h39⟩



theorem first_axis_447_live1858 : Strict 4 4 7 ∧
    scopeAfterP38WideG9Centered1571818 4 4 7 ∧ Cap scopeAfterP38WideG9Centered1571818 4 4 7 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_447_p37_live1858
  have hD : ¬fixedD242772Hit0203 4 4 7 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 4 4 7 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 4 4 7 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 4 4 7 := fun _ _ => by decide +kernel
  exact ⟨hs,(g9_wide_budget_native_scope_exact1818 hs).mpr
      ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩,hC _⟩

#print axioms first_axis_447_p37_live1858
#print axioms first_axis_447_live1858
end RectangularH3.Backwards107

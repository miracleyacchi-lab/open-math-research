import OfficialEvenPureQuota1858
import Pure9108120EarlyScope1858

namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000

/-- Pending scope check only: no GridSpan claim for this new representative. -/
theorem pure9108120_original_p37_live_1858 :
    Strict 9 108 120 ∧ scopeAfterG29D2425660203 9 108 120 ∧
      Cap scopeAfterG29D2425660203 9 108 120 := by
  obtain ⟨hs,h0,_⟩ := pure9108120_live_at_1104_1858
  have hr : expected 9 108 120 = 497 := by decide +kernel
  have hcap (P : Scope) : Cap P 9 108 120 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 9 108 120 := by
    intro h
    exact (by decide : ¬ 350 ≤ 108) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 9 108 120 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 9 108 120 := by
    rintro ⟨k,n,B,hk,hB,_,_,_,_,hE,_,_,_,_,_⟩
    norm_num [deficit,hr] at hE
    omega
  have h42 : ¬ wingA17Next5Hit2018 9 108 120 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 9 108 120 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 9 108 120 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 9 108 120 := by
    intro h
    exact (by decide : ¬ 348 ≤ 108/2) h.2.1
  have h46 : ¬ d8PaperHit2232 9 108 120 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 9 108 120 := by
    intro h
    exact (by decide : ¬ 348 ≤ 108/2) h.2.1
  have h48 : ¬ secondActualHit2258 9 108 120 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 9 108 120 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 9 108 120 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 9 108 120 := by
    unfold oddPencilActualHit2320
    simp only [hr]
    rintro (⟨_,ho,t,u,ht,_,ha,hm,hb,_,_⟩ | ⟨_,ho,t,u,ht,_,ha,hm,hb,_,_⟩ |
      ⟨_,ho,t,u,ht,_,ha,hm,hb,_,_⟩) <;>
      norm_num [L] at hm hb ha <;> omega
  have h52 : ¬ mixedPencilActualHit2342 9 108 120 := by
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,ho,t,u,ht,_,ha,hm,hb,_,hh⟩ | ⟨_,_,ho,t,u,ht,_,ha,hm,hb,_,hh⟩ |
      ⟨_,_,ho,t,u,ht,_,ha,hm,hb,_,hh⟩) <;>
      norm_num [L] at hm hb hh ha <;> omega
  have h53 : ¬ d2Literal458Hit2342 9 108 120 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 9 108 120 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 9 108 120 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 9 108 120 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 9 108 120 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 9 108 120 := by unfold fixedD242566Hit0203; decide +kernel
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


private theorem pure9108120_no_g9_gap1858 (t : ℕ) (ht : 6 ≤ t)
    (ha : 2*t+1 ≤ 9)
    (_hg : expected 9 108 120 + t*(L 9 108-t+1)=9*108) : False := by
  omega

theorem pure9108120_native_current_live1858 :
    Strict 9 108 120 ∧ scopeAfterP38WideG9Centered1571818 9 108 120 ∧
    Cap scopeAfterP38WideG9Centered1571818 9 108 120 := by
  obtain ⟨hs,hp,hcap0⟩ := pure9108120_original_p37_live_1858
  have hcap (P : Scope) : Cap P 9 108 120 := fun _ _ => by decide +kernel
  have h38 : scopeAfterG29D2Both0203 9 108 120 :=
    ⟨hp,hcap0,by unfold fixedD242772Hit0203; decide +kernel⟩
  have he : ¬ thirdG9EvenWideHitP371300 9 108 120 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
    exact pure9108120_no_g9_gap1858 t ht ha hg
  have ho : ¬ thirdG9OddWideHit1444 9 108 120 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
    exact pure9108120_no_g9_gap1858 t ht ha hg
  have hm : ¬ thirdG9MixedHit1702 9 108 120 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,hg,_⟩
    exact pure9108120_no_g9_gap1858 t ht ha hg
  have hc : ¬ centered157Hit1818 9 108 120 := by
    unfold centered157Hit1818
    decide +kernel
  exact ⟨hs,⟨⟨⟨⟨h38,hcap _,he⟩,hcap _,ho⟩,hcap _,hm⟩,hcap _,hc⟩,hcap _⟩

theorem pure9108120_live_after_even_pure_quota_1858 :
    Strict 9 108 120 ∧ scopeAfterEvenPureQuota1858 9 108 120 ∧
      Cap scopeAfterEvenPureQuota1858 9 108 120 := by
  obtain ⟨hs,hp,hc⟩ := pure9108120_native_current_live1858
  have hpair : ¬ centeredPureQuotaPairHit1858 9 108 120 := by
    unfold centeredPureQuotaPairHit1858
    decide +kernel
  have heven : ¬ evenPureQuotaHit1858 9 108 120 := by
    rintro ⟨n,m0,m1,q0,q1,h,_⟩
    omega
  exact ⟨hs,⟨⟨hp,hc,hpair⟩,fun hu hh => hc hu hh.1,heven⟩,fun _ _ => by decide +kernel⟩

#print axioms pure9108120_original_p37_live_1858
#print axioms pure9108120_native_current_live1858
#print axioms pure9108120_live_after_even_pure_quota_1858
end RectangularH3.Backwards107

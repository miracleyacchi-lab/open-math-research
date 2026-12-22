import FirstAxis447CutPureRoster1858
import FirstAxis410131104Live2253

namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_41013_p37_live2253 :
    Strict 4 10 13 ∧ scopeAfterG29D2425660203 4 10 13 ∧
      Cap scopeAfterG29D2425660203 4 10 13 := by
  obtain ⟨hs,h0,_⟩ := first_axis_41013_point1104_live2253
  have hr : expected 4 10 13 = 21 := by decide +kernel
  have hcap (P : Scope) : Cap P 4 10 13 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 4 10 13 := by
    intro h
    exact (by decide : ¬ 350 ≤ 10) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 4 10 13 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 4 10 13 := by
    rintro ⟨k,n,B,hk,hB,_,hsmall,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 4 10 13 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 4 10 13 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 4 10 13 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 4 10 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  have h46 : ¬ d8PaperHit2232 4 10 13 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 4 10 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 4) h.1
  have h48 : ¬ secondActualHit2258 4 10 13 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 4 10 13 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 4 10 13 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 4 10 13 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,_,t,u,ht,he,ha,hm,_,_,hrank⟩ |
      ⟨_,h4,_⟩ | ⟨_,h4,_⟩) <;> norm_num [L] at *
    omega
  have h52 : ¬ mixedPencilActualHit2342 4 10 13 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,he,ha,hm,_,_,hrank⟩ |
      ⟨_,_,h4,_⟩ | ⟨_,_,h4,_⟩) <;> norm_num [L] at *
    omega
  have h53 : ¬ d2Literal458Hit2342 4 10 13 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 4 10 13 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 4 10 13 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 4 10 13 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 4 10 13 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 4 10 13 := by unfold fixedD242566Hit0203; decide +kernel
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



/-- Exact non-vacuity check for the new candidate on the latest accepted P4.
The proof does not assume GridSpan or any numerical witness. -/
theorem first_axis_41013_p4_live2253 : Strict 4 10 13 ∧
    scopeAfterFirstAxis4471858 4 10 13 ∧ Cap scopeAfterFirstAxis4471858 4 10 13 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_41013_p37_live2253
  have hD : ¬fixedD242772Hit0203 4 10 13 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 4 10 13 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 4 10 13 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 4 10 13 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 4 10 13 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 4 10 13 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 4 10 13 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 4 10 13 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hmin := hN.minPairs
    omega
  have h2 : scopeAfterEvenPureQuota1858 4 10 13 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 4 10 13 := by
    rintro ⟨w⟩
    exact (by decide : ¬8≤4) w.ha
  have h3 : scopeAfterPureNumericRoster1858 4 10 13 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 4 10 13 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩

#print axioms first_axis_41013_p37_live2253
#print axioms first_axis_41013_p4_live2253
end RectangularH3.Backwards107

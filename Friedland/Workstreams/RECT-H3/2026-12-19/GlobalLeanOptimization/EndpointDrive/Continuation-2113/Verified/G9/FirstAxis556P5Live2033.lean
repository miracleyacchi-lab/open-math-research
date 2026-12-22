import FirstAxis469Cut2033
import FirstAxis5561104Live2033

namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_556_p37_live2033 :
    Strict 5 5 6 ∧ scopeAfterG29D2425660203 5 5 6 ∧
      Cap scopeAfterG29D2425660203 5 5 6 := by
  obtain ⟨hs,h0,_⟩ := first_axis_556_point1104_live2033
  have hr : expected 5 5 6 = 11 := by decide +kernel
  have hcap (P : Scope) : Cap P 5 5 6 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 5 5 6 := by
    intro h
    exact (by decide : ¬ 350 ≤ 5) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 5 5 6 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 5 5 6 := by
    rintro ⟨k,n,B,hk,hB,_,hsmall,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 5 5 6 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 5 5 6 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 5 5 6 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 5 5 6 := by
    intro h
    exact (by decide : ¬ 25 ≤ 5) h.1
  have h46 : ¬ d8PaperHit2232 5 5 6 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 5 5 6 := by
    intro h
    exact (by decide : ¬ 25 ≤ 5) h.1
  have h48 : ¬ secondActualHit2258 5 5 6 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 5 5 6 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 5 5 6 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 5 5 6 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,h6,_⟩ | ⟨_,_,t,u,ht,he,ha,hm,hB,_,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,_,hrank⟩) <;> norm_num [L] at *
    all_goals
      have hu : u=0 ∨ u=1 := by omega
      rcases hu with rfl | rfl <;> omega
  have h52 : ¬ mixedPencilActualHit2342 5 5 6 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,h6,_⟩ | ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  have h53 : ¬ d2Literal458Hit2342 5 5 6 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 5 5 6 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 5 5 6 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 5 5 6 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 5 5 6 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 5 5 6 := by unfold fixedD242566Hit0203; decide +kernel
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



/-- Exact non-vacuity check for the new candidate on the latest accepted P5.
The proof does not assume GridSpan or any numerical witness. -/
theorem first_axis_556_p5_live2033 : Strict 5 5 6 ∧
    scopeAfterFirstAxis4692033 5 5 6 ∧ Cap scopeAfterFirstAxis4692033 5 5 6 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_556_p37_live2033
  have hD : ¬fixedD242772Hit0203 5 5 6 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 5 5 6 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 5 5 6 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 5 5 6 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 5 5 6 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 5 5 6 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 5 5 6 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 5 5 6 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hmin := hN.minPairs
    omega
  have h2 : scopeAfterEvenPureQuota1858 5 5 6 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 5 5 6 := by
    rintro ⟨w⟩
    exact (by decide : ¬8≤5) w.ha
  have h3 : scopeAfterPureNumericRoster1858 5 5 6 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 5 5 6 := by unfold firstAxis447Hit1858; decide +kernel
  have h4 : scopeAfterFirstAxis4471858 5 5 6 := ⟨h3,hC _,h4n⟩
  have h5n : ¬firstAxis469Hit2033 5 5 6 := by unfold firstAxis469Hit2033; decide +kernel
  exact ⟨hs,⟨h4,hC _,h5n⟩,hC _⟩

#print axioms first_axis_556_p37_live2033
#print axioms first_axis_556_p5_live2033
end RectangularH3.Backwards107

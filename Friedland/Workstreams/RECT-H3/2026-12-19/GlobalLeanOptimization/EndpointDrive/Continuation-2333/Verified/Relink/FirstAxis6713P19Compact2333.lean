import Odd5AfterBelowTwoCut2253
import FirstAxis10BelowSplitCut2113
import FirstAxis447CutPureRoster1858
import FirstAxis67131104Live2253
import OddFourShortShiftCut2159
import OfficialAfterBelowQSymbolic2159
namespace RectangularH3.Backwards107

open ShortPencil.Wide
set_option maxRecDepth 4000


theorem first_axis_6713_p37_live2253 :
    Strict 6 7 13 ∧ scopeAfterG29D2425660203 6 7 13 ∧
      Cap scopeAfterG29D2425660203 6 7 13 := by
  obtain ⟨hs,h0,_⟩ := first_axis_6713_point1104_live2253
  have hr : expected 6 7 13 = 23 := by decide +kernel
  have hcap (P : Scope) : Cap P 6 7 13 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 6 7 13 := by
    intro h
    exact (by decide : ¬ 350 ≤ 7) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 6 7 13 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 6 7 13 := by
    rintro ⟨k,n,B,hk,hB,_,hsmall,_,_,_,_,_,_,_,_⟩
    omega
  have h42 : ¬ wingA17Next5Hit2018 6 7 13 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 6 7 13 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 6 7 13 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 6 7 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 6) h.1
  have h46 : ¬ d8PaperHit2232 6 7 13 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 6 7 13 := by
    intro h
    exact (by decide : ¬ 25 ≤ 6) h.1
  have h48 : ¬ secondActualHit2258 6 7 13 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 6 7 13 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 6 7 13 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 6 7 13 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  have h52 : ¬ mixedPencilActualHit2342 6 7 13 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,_,t,u,ht,ho,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  have h53 : ¬ d2Literal458Hit2342 6 7 13 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 6 7 13 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 6 7 13 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 6 7 13 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 6 7 13 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 6 7 13 := by unfold fixedD242566Hit0203; decide +kernel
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
theorem first_axis_6713_p4_live2253 : Strict 6 7 13 ∧
    scopeAfterFirstAxis4471858 6 7 13 ∧ Cap scopeAfterFirstAxis4471858 6 7 13 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_6713_p37_live2253
  have hD : ¬fixedD242772Hit0203 6 7 13 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 6 7 13 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 6 7 13 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 6 7 13 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 6 7 13 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 6 7 13 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 6 7 13 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 6 7 13 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hmin := hN.minPairs
    omega
  have h2 : scopeAfterEvenPureQuota1858 6 7 13 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 6 7 13 := by
    rintro ⟨w⟩
    exact (by decide : ¬8≤6) w.ha
  have h3 : scopeAfterPureNumericRoster1858 6 7 13 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 6 7 13 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩

#print axioms first_axis_6713_p37_live2253
#print axioms first_axis_6713_p4_live2253


theorem first_axis_6713_p12_live2253 :
    Strict 6 7 13 ∧ scopeAfterFirstAxis10BelowSplit2113 6 7 13 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 6 7 13 := by
  obtain ⟨hs,h4,hc4⟩ := first_axis_6713_p4_live2253
  have hcap (P : Scope) : Cap P 6 7 13 := fun _ _ => by decide +kernel
  have h5 : scopeAfterFirstAxis4692033 6 7 13 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 6 7 13 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 6 7 13 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 6 7 13 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 6 7 13 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 6 7 13 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 6 7 13 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 6 7 13 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 6 7 13 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 6 7 13 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 6 7 13 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 6 7 13 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 6 7 13 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩

#print axioms first_axis_6713_p12_live2253


theorem first_axis_6713_p13_live2253 :
    Strict 6 7 13 ∧ scopeAfterBelowQSymbolic2159 6 7 13 ∧
      Cap scopeAfterBelowQSymbolic2159 6 7 13 := by
  obtain ⟨hs,h12,hc12⟩ := first_axis_6713_p12_live2253
  have hno : ¬belowQSymbolicHit2159 6 7 13 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms first_axis_6713_p13_live2253

theorem first_axis_6713_p16_live2253 : Strict 6 7 13 ∧ scopeAfterOddFourShortShift2159 6 7 13 ∧
    Cap scopeAfterOddFourShortShift2159 6 7 13 := by
  obtain ⟨hs,h13,hc13⟩ := first_axis_6713_p13_live2253
  have hcap (P : Scope) : Cap P 6 7 13 := fun _ _ => by decide +kernel
  have n14 : ¬odd6ShortShiftHit2159 6 7 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h14 : scopeAfterOdd6ShortShift2159 6 7 13 := ⟨h13,hc13,n14⟩
  have n15 : ¬oddShortTailHit2159 6 7 13 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
  have h15 : scopeAfterOddShortTail2159 6 7 13 := ⟨h14,hcap _,n15⟩
  have n16 : ¬oddFourShortShiftHit2159 6 7 13 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
  exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
#print axioms first_axis_6713_p16_live2253


theorem first_axis_6713_p19_live2333 : Strict 6 7 13 ∧ scopeAfterOdd5ShortShift2253 6 7 13 ∧
    Cap scopeAfterOdd5ShortShift2253 6 7 13 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_6713_p16_live2253
  have n17 : ¬fourShortShiftHit2253 6 7 13 := by unfold fourShortShiftHit2253; decide
  have h17 : scopeAfterFourShortShift2253 6 7 13 := ⟨hp,hc,n17⟩
  have hc17 : Cap scopeAfterFourShortShift2253 6 7 13 := fun hu hi => hc hu hi.1
  have n18 : ¬belowTwoSymbolicHit2253 6 7 13 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
  have h18 : scopeAfterBelowTwoSymbolic2253 6 7 13 := ⟨h17,hc17,n18⟩
  have hc18 : Cap scopeAfterBelowTwoSymbolic2253 6 7 13 := fun hu hi => hc17 hu hi.1
  have n19 : ¬odd5ShortShiftHit2253 6 7 13 := by rintro ⟨m,hm,ha,hb,hc⟩; omega
  exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩
#print axioms first_axis_6713_p19_live2333
end RectangularH3.Backwards107

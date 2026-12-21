import OfficialSmallSecond2320
import AdaptiveRemainderLive2258

namespace RectangularH3.Backwards107

theorem small_second_5_7_19_live_p26_2320 :
    Strict 5 7 19 ∧ scopeAfterAdaptiveBalanced2258 5 7 19 ∧
      Cap scopeAfterAdaptiveBalanced2258 5 7 19 := by
  have hcap (P : Scope) : Cap P 5 7 19 := fun _ _ => by decide +kernel
  have hfin : ¬ (5,7) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 5 7 19 = 23 := by decide +kernel
  have hs : Strict 5 7 19 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 5 7 19 := by
    rintro ⟨k,n,B,hk,hkb,_,hKT,_,_,_,_,_,_,_,_⟩
    omega
  have hno5 : ¬ wingA17Next5Hit2018 5 7 19 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 5 7 19 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 5 7 19 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 5 7 19 := by
    intro h; have hh := h.2.1; change 348 ≤ 7/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 5 7 19 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 5 7 19 := by
    intro h; have hh := h.2.1; change 348 ≤ 7/2 at hh; omega
  refine ⟨hs,⟨⟨⟨⟨⟨⟨⟨?_,hcap _,hno⟩,hcap _,hno5⟩,hcap _,hno6⟩,hcap _,hno7⟩,hcap _,hnoB⟩,hcap _,hnoD⟩,hcap _,hnoA⟩,hcap _⟩
  norm_num [scopeBeforeHigherStaticBudget2018,scopeAfterHigherWideSqrt1828,higherWideSqrtHit1828,scopeAfterA17FifthD9AndD71104,case3aD7FixedRankHit1031,scopeAfterThirdWingA17FifthD91031,scopeAfterCase3aD9A17Fourth1031,case3aD9FixedRankHit1031,thirdWingA17FifthD9Hit1031,scopeAfterThirdWingA17Fourth1015,thirdWingA17FourthHit1015,scopeAfterCase3aTwoOddA17Third1000,sharedSpineCase3aTwoOddResidualHit1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,scopeAfterCase3aTwoAndHighInteger0941,sharedSpineCase3aHighIntegerHit0941,sharedSpineCase3aHighHit0848,scopeAfterCase3aTwoInteger0941,sharedSpineCase3aTwoIntegerHit0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,sharedSpineCase3aLowIntegerHit0925,scopeAfterThirdWingA17First0925,thirdWingA17SecondHit0925,thirdWingA17FirstHit0910,deficit,
    scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
    thirdMatchingResidueHitNext,thirdPencilHitNext,thirdSpareOwnerHitNext,sixOneActualHit,
    thirdG9PureHitNext,thirdArchiveBinaryHitNext,thirdWideNonFourHitNext,thirdDirectFourHitNext,
    thirdAllFourHitNext,thirdArchiveOutsideHitNext,archiveWingConstructiveHitNext,
    thirdWingG9PureHit2305,thirdWingThinA14FirstHit2329,thirdWingThinA14SecondHit2348,
    thirdWingThinA15FirstHit0004,thirdWingThinA15SecondHit0004,thirdWingThinA15ThirdHit0024,
    centeredSevenPairedHit0115,bandCheapHit0158,allPencilSpareHit0243,
    ShortPencil.Wide.Certified,ShortPencil.Wide.Gate,ShortPencil.Wide.slots,
    Packet.Multi.Spare.Slice,allBoundaryMatchingHit0702,Boundary.Matching.Covers,
    Boundary.Matching.Gate,Boundary.Matching.maxOwners,L,Upper]


theorem small_second_5_7_19_live_p28_2320 :
    Strict 5 7 19 ∧ scopeAfterAdaptiveRemainder2258 5 7 19 ∧
      Cap scopeAfterAdaptiveRemainder2258 5 7 19 := by
  obtain ⟨hs,hp,hcap⟩ := small_second_5_7_19_live_p26_2320
  have h2 : ¬ secondActualHit2258 5 7 19 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  have hr : ¬ remainderActualHit2258 5 7 19 := by unfold remainderActualHit2258; decide +kernel
  have hc : Cap scopeAfterAdaptiveSecond2258 5 7 19 := fun hu h => hcap hu h.1
  exact ⟨hs,⟨⟨hp,hcap,h2⟩,hc,hr⟩,fun hu h => hc hu h.1⟩

theorem small_second_5_7_19_hit_2320 : smallSecondActualHit2320 5 7 19 := by
  unfold smallSecondActualHit2320
  decide +kernel

theorem small_second_5_7_19_grid_2320 : GridSpan 5 7 19 23 :=
  valid_small_second_actual_2320 small_second_5_7_19_live_p28_2320.1
    small_second_5_7_19_hit_2320

private theorem still_live_small_second_2320 {a b c : ℕ}
    (h : scopeAfterAdaptiveRemainder2258 a b c ∧ Cap scopeAfterAdaptiveRemainder2258 a b c)
    (hno : ¬smallSecondActualHit2320 a b c) :
    scopeAfterSmallSecond2320 a b c ∧ Cap scopeAfterSmallSecond2320 a b c :=
  ⟨⟨h.1,h.2,hno⟩,fun hu hx => h.2 hu hx.1⟩

theorem band_still_live_small_second_2320 :
    scopeAfterSmallSecond2320 13 13 95 ∧ Cap scopeAfterSmallSecond2320 13 13 95 :=
  still_live_small_second_2320 band_still_live_remainder_2258 (by unfold smallSecondActualHit2320; decide +kernel)

theorem g29_still_live_small_second_2320 :
    scopeAfterSmallSecond2320 25 47 75 ∧ Cap scopeAfterSmallSecond2320 25 47 75 :=
  still_live_small_second_2320 g29_still_live_remainder_2258 (by unfold smallSecondActualHit2320; decide +kernel)

#print axioms small_second_5_7_19_live_p28_2320
#print axioms small_second_5_7_19_hit_2320
#print axioms small_second_5_7_19_grid_2320
#print axioms band_still_live_small_second_2320
#print axioms g29_still_live_small_second_2320
end RectangularH3.Backwards107

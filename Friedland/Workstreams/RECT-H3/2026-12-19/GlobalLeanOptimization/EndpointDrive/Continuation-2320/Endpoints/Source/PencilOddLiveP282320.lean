import OfficialAdaptiveRemainder2258
namespace RectangularH3.Backwards107
theorem odd_25_25_91_live_P26_2320 :
    Strict 25 25 91 ∧ scopeAfterAdaptiveBalanced2258 25 25 91 ∧
      Cap scopeAfterAdaptiveBalanced2258 25 25 91 := by
  have hcap (P : Scope) : Cap P 25 25 91 := fun _ _ => by decide +kernel
  have hfin : ¬ (25,25) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 25 25 91 = 410 := by decide +kernel
  have hs : Strict 25 25 91 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 25 25 91 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
    change 215 < 91 at he
    omega
  have hno5 : ¬ wingA17Next5Hit2018 25 25 91 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 25 25 91 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 25 25 91 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 25 25 91 := by
    intro h; have hh := h.2.1; change 348 ≤ 25/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 25 25 91 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 25 25 91 := by
    intro h; have hh := h.2.1; change 348 ≤ 25/2 at hh; omega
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


theorem odd_25_25_91_live_P28_2320 :
    Strict 25 25 91 ∧ scopeAfterAdaptiveRemainder2258 25 25 91 ∧ Cap scopeAfterAdaptiveRemainder2258 25 25 91 := by
  obtain ⟨hs,hp,hc⟩ := odd_25_25_91_live_P26_2320
  have hsecond : ¬ secondActualHit2258 25 25 91 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  have hrem : ¬ remainderActualHit2258 25 25 91 := by
    unfold remainderActualHit2258
    decide +kernel
  let h27 : scopeAfterAdaptiveSecond2258 25 25 91 := ⟨hp,hc,hsecond⟩
  have hc27 : Cap scopeAfterAdaptiveSecond2258 25 25 91 := fun hu hn => hc hu hn.1
  exact ⟨hs,⟨h27,hc27,hrem⟩,fun hu hn => hc27 hu hn.1⟩

#print axioms odd_25_25_91_live_P28_2320
theorem odd_25_26_69_live_P26_2320 :
    Strict 25 26 69 ∧ scopeAfterAdaptiveBalanced2258 25 26 69 ∧
      Cap scopeAfterAdaptiveBalanced2258 25 26 69 := by
  have hcap (P : Scope) : Cap P 25 26 69 := fun _ _ => by decide +kernel
  have hfin : ¬ (25,26) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 25 26 69 = 381 := by decide +kernel
  have hs : Strict 25 26 69 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 25 26 69 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
    change 269 < 69 at he
    omega
  have hno5 : ¬ wingA17Next5Hit2018 25 26 69 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 25 26 69 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 25 26 69 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 25 26 69 := by
    intro h; have hh := h.2.1; change 348 ≤ 26/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 25 26 69 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 25 26 69 := by
    intro h; have hh := h.2.1; change 348 ≤ 26/2 at hh; omega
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


theorem odd_25_26_69_live_P28_2320 :
    Strict 25 26 69 ∧ scopeAfterAdaptiveRemainder2258 25 26 69 ∧ Cap scopeAfterAdaptiveRemainder2258 25 26 69 := by
  obtain ⟨hs,hp,hc⟩ := odd_25_26_69_live_P26_2320
  have hsecond : ¬ secondActualHit2258 25 26 69 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  have hrem : ¬ remainderActualHit2258 25 26 69 := by
    unfold remainderActualHit2258
    decide +kernel
  let h27 : scopeAfterAdaptiveSecond2258 25 26 69 := ⟨hp,hc,hsecond⟩
  have hc27 : Cap scopeAfterAdaptiveSecond2258 25 26 69 := fun hu hn => hc hu hn.1
  exact ⟨hs,⟨h27,hc27,hrem⟩,fun hu hn => hc27 hu hn.1⟩

#print axioms odd_25_26_69_live_P28_2320
end RectangularH3.Backwards107

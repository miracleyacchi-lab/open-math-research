import OfficialOddPencil2320
namespace RectangularH3.Backwards107
open ShortPencil.Wide
theorem mixed_37_65_109_live_P26_2342 :
    Strict 37 65 109 ∧ scopeAfterAdaptiveBalanced2258 37 65 109 ∧
      Cap scopeAfterAdaptiveBalanced2258 37 65 109 := by
  have hcap (P : Scope) : Cap P 37 65 109 := fun _ _ => by decide +kernel
  have hfin : ¬ (37,65) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 37 65 109 = 1255 := by decide +kernel
  have hs : Strict 37 65 109 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 37 65 109 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
    change 1150 < 109 at he
    omega
  have hno5 : ¬ wingA17Next5Hit2018 37 65 109 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 37 65 109 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 37 65 109 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 37 65 109 := by
    intro h; have hh := h.2.1; change 348 ≤ 65/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 37 65 109 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 37 65 109 := by
    intro h; have hh := h.2.1; change 348 ≤ 65/2 at hh; omega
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


theorem mixed_37_65_109_live_P30_2342 :
    Strict 37 65 109 ∧ scopeAfterOddPencil2320 37 65 109 ∧ Cap scopeAfterOddPencil2320 37 65 109 := by
  obtain ⟨hs,hp,hc⟩ := mixed_37_65_109_live_P26_2342
  have hsecond : ¬ secondActualHit2258 37 65 109 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  have hrem : ¬ remainderActualHit2258 37 65 109 := by
    unfold remainderActualHit2258
    decide +kernel
  have hsmall : ¬ smallSecondActualHit2320 37 65 109 := by
    unfold smallSecondActualHit2320
    decide +kernel
  have hr : expected 37 65 109 = 1255 := by decide +kernel
  have hodd : ¬ oddPencilActualHit2320 37 65 109 := by
    unfold oddPencilActualHit2320
    simp only [hr]
    rintro (⟨_,_,t,u,_,_,hta,hm,hc,_,hu⟩ | ⟨_,_,t,u,_,_,hta,hm,hc,_,hu⟩ | ⟨_,_,t,u,_,_,hta,hm,hc,_,hu⟩)
    · norm_num [L] at hm hc
      have hu' : u≤13 := by omega
      interval_cases u <;> norm_num at hu
    · norm_num [L] at hc
      omega
    · norm_num [L] at hc
      omega
  let h27 : scopeAfterAdaptiveSecond2258 37 65 109 := ⟨hp,hc,hsecond⟩
  have hc27 : Cap scopeAfterAdaptiveSecond2258 37 65 109 := fun hu hn => hc hu hn.1
  let h28 : scopeAfterAdaptiveRemainder2258 37 65 109 := ⟨h27,hc27,hrem⟩
  have hc28 : Cap scopeAfterAdaptiveRemainder2258 37 65 109 := fun hu hn => hc27 hu hn.1
  let h29 : scopeAfterSmallSecond2320 37 65 109 := ⟨h28,hc28,hsmall⟩
  have hc29 : Cap scopeAfterSmallSecond2320 37 65 109 := fun hu hn => hc28 hu hn.1
  exact ⟨hs,⟨h29,hc29,hodd⟩,fun hu hn => hc29 hu hn.1⟩

#print axioms mixed_37_65_109_live_P30_2342
theorem mixed_18_23_28_live_P26_2342 :
    Strict 18 23 28 ∧ scopeAfterAdaptiveBalanced2258 18 23 28 ∧
      Cap scopeAfterAdaptiveBalanced2258 18 23 28 := by
  have hcap (P : Scope) : Cap P 18 23 28 := fun _ _ => by decide +kernel
  have hfin : ¬ (18,23) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 18 23 28 = 174 := by decide +kernel
  have hs : Strict 18 23 28 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 18 23 28 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
    change 240 < 28 at he
    omega
  have hno5 : ¬ wingA17Next5Hit2018 18 23 28 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 18 23 28 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 18 23 28 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 18 23 28 := by
    intro h; have hh := h.2.1; change 348 ≤ 23/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 18 23 28 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 18 23 28 := by
    intro h; have hh := h.2.1; change 348 ≤ 23/2 at hh; omega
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


theorem mixed_18_23_28_live_P30_2342 :
    Strict 18 23 28 ∧ scopeAfterOddPencil2320 18 23 28 ∧ Cap scopeAfterOddPencil2320 18 23 28 := by
  obtain ⟨hs,hp,hc⟩ := mixed_18_23_28_live_P26_2342
  have hsecond : ¬ secondActualHit2258 18 23 28 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  have hrem : ¬ remainderActualHit2258 18 23 28 := by
    unfold remainderActualHit2258
    decide +kernel
  have hsmall : ¬ smallSecondActualHit2320 18 23 28 := by
    unfold smallSecondActualHit2320
    decide +kernel
  have hr : expected 18 23 28 = 174 := by decide +kernel
  have hodd : ¬ oddPencilActualHit2320 18 23 28 := by
    unfold oddPencilActualHit2320
    simp only [hr]
    rintro (⟨_,hh,t,u,_,_,hta,hm,hc,_,hu⟩ | ⟨_,hh,t,u,_,_,hta,hm,hc,_,hu⟩ | ⟨_,hh,t,u,_,_,hta,hm,hc,_,hu⟩)
    · omega
    · norm_num [L] at hm hc
      have hu' : u≤9 := by omega
      interval_cases u <;> norm_num at hu
    · omega
  let h27 : scopeAfterAdaptiveSecond2258 18 23 28 := ⟨hp,hc,hsecond⟩
  have hc27 : Cap scopeAfterAdaptiveSecond2258 18 23 28 := fun hu hn => hc hu hn.1
  let h28 : scopeAfterAdaptiveRemainder2258 18 23 28 := ⟨h27,hc27,hrem⟩
  have hc28 : Cap scopeAfterAdaptiveRemainder2258 18 23 28 := fun hu hn => hc27 hu hn.1
  let h29 : scopeAfterSmallSecond2320 18 23 28 := ⟨h28,hc28,hsmall⟩
  have hc29 : Cap scopeAfterSmallSecond2320 18 23 28 := fun hu hn => hc28 hu hn.1
  exact ⟨hs,⟨h29,hc29,hodd⟩,fun hu hn => hc29 hu hn.1⟩

#print axioms mixed_18_23_28_live_P30_2342
end RectangularH3.Backwards107

import OfficialAdaptiveSecond2258
import BalancedQuotaLiteral2232

namespace RectangularH3.Backwards107

theorem odd_second_13_16_166_live_2258 :
    Strict 13 16 166 ∧ scopeAfterAdaptiveBalanced2258 13 16 166 ∧
      Cap scopeAfterAdaptiveBalanced2258 13 16 166 := by
  have hcap (P : Scope) : Cap P 13 16 166 := fun _ _ => by decide +kernel
  have hfin : ¬ (13,16) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 13 16 166 = 179 := by decide +kernel
  have hs : Strict 13 16 166 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 13 16 166 := by
    rintro ⟨k,n,B,_,hkB,_,hkb,_,_,_,_,_,_,_,hOpp⟩
    have hk : k ≤ 4 := by omega
    have hq : (k : ℚ) ≤ 4 := by exact_mod_cast hk
    norm_num [L,deficit,hr] at hOpp
    linarith only [hOpp,hq]
  have hno5 : ¬ wingA17Next5Hit2018 13 16 166 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 13 16 166 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 13 16 166 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 13 16 166 := by
    intro h; have hh := h.2.1; change 348 ≤ 16/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 13 16 166 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 13 16 166 := by
    intro h; have hh := h.2.1; change 348 ≤ 16/2 at hh; omega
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
  <;> decide +kernel

theorem odd_second_13_16_166_hit_2258 : oddSecondActualHit2258 13 16 166 := by
  unfold oddSecondActualHit2258
  decide +kernel

theorem odd_second_13_16_166_grid_2258 : GridSpan 13 16 166 179 :=
  valid_odd_second_actual_2258 odd_second_13_16_166_live_2258.1 odd_second_13_16_166_hit_2258

#print axioms odd_second_13_16_166_live_2258
#print axioms odd_second_13_16_166_grid_2258

theorem integer_second_13_15_155_live_2258 :
    Strict 13 15 155 ∧ scopeAfterAdaptiveBalanced2258 13 15 155 ∧
      Cap scopeAfterAdaptiveBalanced2258 13 15 155 := by
  have hcap (P : Scope) : Cap P 13 15 155 := fun _ _ => by decide +kernel
  have hfin : ¬ (13,15) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 13 15 155 = 167 := by decide +kernel
  have hs : Strict 13 15 155 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 13 15 155 := by
    rintro ⟨k,n,B,_,hkB,_,hkb,_,_,_,_,_,_,_,hOpp⟩
    have hk : k ≤ 3 := by omega
    have hq : (k : ℚ) ≤ 3 := by exact_mod_cast hk
    norm_num [L,deficit,hr] at hOpp
    linarith only [hOpp,hq]
  have hno5 : ¬ wingA17Next5Hit2018 13 15 155 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 13 15 155 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 13 15 155 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 13 15 155 := by
    intro h; have hh := h.2.1; change 348 ≤ 15/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 13 15 155 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 13 15 155 := by
    intro h; have hh := h.2.1; change 348 ≤ 15/2 at hh; omega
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
  <;> decide +kernel

theorem integer_second_13_15_155_hit_2258 : integerSecondActualHit2258 13 15 155 := by
  unfold integerSecondActualHit2258
  decide +kernel

theorem integer_second_13_15_155_grid_2258 : GridSpan 13 15 155 167 :=
  valid_integer_second_actual_2258 integer_second_13_15_155_live_2258.1 integer_second_13_15_155_hit_2258


theorem odd_second_13_16_166_excluded_2258 :
    ¬ scopeAfterAdaptiveSecond2258 13 16 166 :=
  fun h => h.2.2 (Or.inl odd_second_13_16_166_hit_2258)

#print axioms odd_second_13_16_166_excluded_2258

theorem integer_second_13_15_155_excluded_2258 :
    ¬ scopeAfterAdaptiveSecond2258 13 15 155 :=
  fun h => h.2.2 (Or.inr integer_second_13_15_155_hit_2258)

#print axioms integer_second_13_15_155_excluded_2258

theorem band_not_second_actual_2258 : ¬ secondActualHit2258 13 13 95 := by
  unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
  decide +kernel

theorem g29_not_second_actual_2258 : ¬ secondActualHit2258 25 47 75 := by
  unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
  decide +kernel

#print axioms integer_second_13_15_155_live_2258
#print axioms integer_second_13_15_155_grid_2258
#print axioms band_not_second_actual_2258
#print axioms g29_not_second_actual_2258
end RectangularH3.Backwards107

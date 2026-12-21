import OfficialAdaptiveRemainder2258
import AdaptiveQuotaLiteral2258

namespace RectangularH3.Backwards107

theorem remainder_14_18_159_live_2258 :
    Strict 14 18 159 ∧ scopeAfterAdaptiveBalanced2258 14 18 159 ∧
      Cap scopeAfterAdaptiveBalanced2258 14 18 159 := by
  have hcap (P : Scope) : Cap P 14 18 159 := fun _ _ => by decide +kernel
  have hfin : ¬ (14,18) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 14 18 159 = 212 := by decide +kernel
  have hs : Strict 14 18 159 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 14 18 159 := by
    rintro ⟨k,n,B,_,hkB,_,hkb,_,_,_,_,_,_,_,hOpp⟩
    have hk : k ≤ 4 := by omega
    have hq : (k : ℚ) ≤ 4 := by exact_mod_cast hk
    norm_num [L,deficit,hr] at hOpp
    linarith only [hOpp,hq]
  have hno5 : ¬ wingA17Next5Hit2018 14 18 159 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 14 18 159 := by
    intro h; have := h.1; omega
  have hno7 : ¬ wingA17LastHit2232 14 18 159 := by
    intro h; have := h.1; omega
  have hnoB : ¬ balancedQuotaHit2232 14 18 159 := by
    intro h; have hh := h.2.1; change 348 ≤ 18/2 at hh; omega
  have hnoD : ¬ d8PaperHit2232 14 18 159 := by
    intro h; rcases h with ⟨ha,hb,_,_⟩; omega
  have hnoA : ¬ adaptiveBalancedQuotaHit2258 14 18 159 := by
    intro h; have hh := h.2.1; change 348 ≤ 18/2 at hh; omega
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

theorem remainder_14_18_159_hit_2258 : remainderActualHit2258 14 18 159 := by
  unfold remainderActualHit2258
  decide +kernel

theorem remainder_14_18_159_grid_2258 : GridSpan 14 18 159 212 :=
  valid_remainder_actual_2258 remainder_14_18_159_live_2258.1 remainder_14_18_159_hit_2258



theorem remainder_14_18_159_live_before_cut_2258 :
    scopeAfterAdaptiveSecond2258 14 18 159 ∧ Cap scopeAfterAdaptiveSecond2258 14 18 159 := by
  obtain ⟨_,hp,hc⟩ := remainder_14_18_159_live_2258
  have hh : ¬ secondActualHit2258 14 18 159 := by
    unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  exact ⟨⟨hp,hc,hh⟩,fun hu hn => hc hu hn.1⟩

theorem remainder_14_18_159_excluded_2258 :
    ¬ scopeAfterAdaptiveRemainder2258 14 18 159 :=
  fun h => h.2.2 remainder_14_18_159_hit_2258

private theorem still_live_remainder_2258 {a b c : ℕ}
    (h : scopeAfterAdaptiveBalanced2258 a b c ∧ Cap scopeAfterAdaptiveBalanced2258 a b c)
    (h₁ : ¬ secondActualHit2258 a b c) (h₂ : ¬ remainderActualHit2258 a b c) :
    scopeAfterAdaptiveRemainder2258 a b c ∧ Cap scopeAfterAdaptiveRemainder2258 a b c := by
  have hp : scopeAfterAdaptiveSecond2258 a b c := ⟨h.1,h.2,h₁⟩
  have hc : Cap scopeAfterAdaptiveSecond2258 a b c := fun hu hn => h.2 hu hn.1
  exact ⟨⟨hp,hc,h₂⟩,fun hu hn => hc hu hn.1⟩

theorem band_still_live_remainder_2258 :
    scopeAfterAdaptiveRemainder2258 13 13 95 ∧ Cap scopeAfterAdaptiveRemainder2258 13 13 95 := by
  apply still_live_remainder_2258 band_still_live_adaptive_2258
  · unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  · unfold remainderActualHit2258
    decide +kernel

theorem g29_still_live_remainder_2258 :
    scopeAfterAdaptiveRemainder2258 25 47 75 ∧ Cap scopeAfterAdaptiveRemainder2258 25 47 75 := by
  apply still_live_remainder_2258 g29_still_live_adaptive_2258
  · unfold secondActualHit2258 oddSecondActualHit2258 integerSecondActualHit2258
    decide +kernel
  · unfold remainderActualHit2258
    decide +kernel

#print axioms remainder_14_18_159_live_before_cut_2258
#print axioms remainder_14_18_159_grid_2258
#print axioms remainder_14_18_159_excluded_2258
#print axioms band_still_live_remainder_2258
#print axioms g29_still_live_remainder_2258
end RectangularH3.Backwards107

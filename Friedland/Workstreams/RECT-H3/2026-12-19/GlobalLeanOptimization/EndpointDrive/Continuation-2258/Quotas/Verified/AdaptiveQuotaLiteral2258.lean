import OfficialAdaptiveBalancedQuota2258
import BalancedQuotaLiteral2232

namespace RectangularH3.Backwards107

theorem adaptive_235_696_933_live_p22_2258 :
    Strict 235 696 933 ∧ scopeAfterA17Next62018 235 696 933 ∧
      Cap scopeAfterA17Next62018 235 696 933 := by
  have hcap (P : Scope) : Cap P 235 696 933 := fun _ _ => by decide +kernel
  have hfin : ¬ (235,696) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 235 696 933 = 81956 := by decide +kernel
  have hs : Strict 235 696 933 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 235 696 933 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hE,_⟩
    change 81604 < 933 at hE
    omega
  have hno5 : ¬ wingA17Next5Hit2018 235 696 933 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 235 696 933 := by
    intro h; have := h.1; omega
  refine ⟨hs,⟨⟨⟨?_,hcap _,hno⟩,hcap _,hno5⟩,hcap _,hno6⟩,hcap _⟩
  norm_num [scopeAfterHigherWideSqrt1828,higherWideSqrtHit1828,scopeAfterA17FifthD9AndD71104,case3aD7FixedRankHit1031,scopeAfterThirdWingA17FifthD91031,scopeAfterCase3aD9A17Fourth1031,case3aD9FixedRankHit1031,thirdWingA17FifthD9Hit1031,scopeAfterThirdWingA17Fourth1015,thirdWingA17FourthHit1015,scopeAfterCase3aTwoOddA17Third1000,sharedSpineCase3aTwoOddResidualHit1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,scopeAfterCase3aTwoAndHighInteger0941,sharedSpineCase3aHighIntegerHit0941,sharedSpineCase3aHighHit0848,scopeAfterCase3aTwoInteger0941,sharedSpineCase3aTwoIntegerHit0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,sharedSpineCase3aLowIntegerHit0925,scopeAfterThirdWingA17First0925,thirdWingA17SecondHit0925,thirdWingA17FirstHit0910,deficit,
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

theorem adaptive_235_696_933_live_p23_2258 :
    Strict 235 696 933 ∧ scopeAfterA17Last2232 235 696 933 ∧
      Cap scopeAfterA17Last2232 235 696 933 := by
  obtain ⟨hs,hp,hcap⟩ := adaptive_235_696_933_live_p22_2258
  exact ⟨hs,⟨hp,hcap,fun h => by have := h.1; omega⟩,fun hu hn => hcap hu hn.1⟩


theorem adaptive_235_696_933_not_old_quota_2258 : ¬ balancedQuotaHit2232 235 696 933 := by
  intro h
  have hzero := (h.2.2.2.2 ⟨0,by decide⟩).2.2.2.2
  change 1742≤1740 at hzero
  omega

theorem adaptive_235_696_933_live_p25_2258 :
    Strict 235 696 933 ∧ scopeAfterBalancedD8Paper2232 235 696 933 ∧
      Cap scopeAfterBalancedD8Paper2232 235 696 933 := by
  obtain ⟨hs,hp,hcap⟩ := adaptive_235_696_933_live_p23_2258
  have h24 : scopeAfterBalancedQuotas2232 235 696 933 :=
    ⟨hp,hcap,adaptive_235_696_933_not_old_quota_2258⟩
  have hc24 : Cap scopeAfterBalancedQuotas2232 235 696 933 :=
    fun hu hx => hcap hu hx.1
  have hh : ¬d8PaperHit2232 235 696 933 := by
    intro h; have := h.1; omega
  exact ⟨hs,⟨h24,hc24,hh⟩,fun hu hx => hc24 hu hx.1⟩

theorem adaptive_235_696_933_hit_2258 : adaptiveBalancedQuotaHit2258 235 696 933 := by
  unfold adaptiveBalancedQuotaHit2258
  decide +kernel

theorem adaptive_235_696_933_grid_2258 : GridSpan 235 696 933 81956 :=
  valid_adaptive_balanced_quota_2258 adaptive_235_696_933_live_p25_2258.1
    adaptive_235_696_933_hit_2258

private theorem keep_fixed_adaptive_2258 {a b c : ℕ}
    (h : scopeAfterBalancedQuotas2232 a b c ∧ Cap scopeAfterBalancedQuotas2232 a b c)
    (hd8 : ¬d8PaperHit2232 a b c) (hb : b<696) :
    scopeAfterAdaptiveBalanced2258 a b c ∧ Cap scopeAfterAdaptiveBalanced2258 a b c := by
  have hp : scopeAfterBalancedD8Paper2232 a b c := ⟨h.1,h.2,hd8⟩
  have hcap : Cap scopeAfterBalancedD8Paper2232 a b c := fun hu hx => h.2 hu hx.1
  refine ⟨⟨hp,hcap,?_⟩,fun hu hx => hcap hu hx.1⟩
  intro hh
  have hh' := hh.2.1
  change 348 ≤ b/2 at hh'
  omega

theorem band_still_live_adaptive_2258 :
    scopeAfterAdaptiveBalanced2258 13 13 95 ∧ Cap scopeAfterAdaptiveBalanced2258 13 13 95 :=
  keep_fixed_adaptive_2258 band_live_after_balanced_2232 (by unfold d8PaperHit2232; decide) (by decide)

theorem g29_still_live_adaptive_2258 :
    scopeAfterAdaptiveBalanced2258 25 47 75 ∧ Cap scopeAfterAdaptiveBalanced2258 25 47 75 :=
  keep_fixed_adaptive_2258 g29_live_after_balanced_2232 (by unfold d8PaperHit2232; decide) (by decide)

#print axioms adaptive_235_696_933_not_old_quota_2258
#print axioms adaptive_235_696_933_live_p25_2258
#print axioms adaptive_235_696_933_hit_2258
#print axioms adaptive_235_696_933_grid_2258
#print axioms band_still_live_adaptive_2258
#print axioms g29_still_live_adaptive_2258
end RectangularH3.Backwards107

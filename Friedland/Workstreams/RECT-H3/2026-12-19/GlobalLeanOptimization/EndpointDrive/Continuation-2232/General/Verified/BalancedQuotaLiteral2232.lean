import OfficialBalancedQuotas2232

namespace RectangularH3.Backwards107

theorem balanced_117_696_814_live_p22_2232 :
    Strict 117 696 814 ∧ scopeAfterA17Next62018 117 696 814 ∧
      Cap scopeAfterA17Next62018 117 696 814 := by
  have hcap (P : Scope) : Cap P 117 696 814 := fun _ _ => by decide +kernel
  have hfin : ¬ (117,696) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 117 696 814 = 40792 := by decide +kernel
  have hs : Strict 117 696 814 := by constructor <;> decide
  have hno : ¬ higherStaticBudgetHit2018 117 696 814 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hE,_⟩
    change 40640 < 814 at hE
    omega
  have hno5 : ¬ wingA17Next5Hit2018 117 696 814 := by
    intro h; have := h.1; omega
  have hno6 : ¬ wingA17Next6Hit2018 117 696 814 := by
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
  decide +kernel

theorem balanced_117_696_814_live_p23_2232 :
    Strict 117 696 814 ∧ scopeAfterA17Last2232 117 696 814 ∧
      Cap scopeAfterA17Last2232 117 696 814 := by
  obtain ⟨hs,hp,hcap⟩ := balanced_117_696_814_live_p22_2232
  exact ⟨hs,⟨hp,hcap,fun h => by have := h.1; omega⟩,fun hu hn => hcap hu hn.1⟩

theorem balanced_117_696_814_hit_2232 : balancedQuotaHit2232 117 696 814 := by
  unfold balancedQuotaHit2232
  decide +kernel

theorem balanced_117_696_814_grid_2232 : GridSpan 117 696 814 40792 :=
  valid_balanced_quota_hit_2232 balanced_117_696_814_live_p23_2232.1
    balanced_117_696_814_hit_2232

/-- The three primary physical endpoints all have b<696. They remain
under the genuinely enlarged cut, with the old full-plateau condition. -/
private theorem keep_balanced_fixed_2232 {a b c : ℕ}
    (h : scopeAfterA17Last2232 a b c ∧ Cap scopeAfterA17Last2232 a b c)
    (hb : b<696) :
    scopeAfterBalancedQuotas2232 a b c ∧ Cap scopeAfterBalancedQuotas2232 a b c := by
  refine ⟨⟨h.1,h.2,?_⟩,fun hu hp => h.2 hu hp.1⟩
  intro hh
  have hh' := hh.2.1
  change 348 ≤ b/2 at hh'
  omega

theorem band_live_after_balanced_2232 :
    scopeAfterBalancedQuotas2232 13 13 95 ∧ Cap scopeAfterBalancedQuotas2232 13 13 95 :=
  keep_balanced_fixed_2232 band_live_after_a17last_2232 (by decide)

theorem d8_live_after_balanced_2232 :
    scopeAfterBalancedQuotas2232 13 38 375 ∧ Cap scopeAfterBalancedQuotas2232 13 38 375 :=
  keep_balanced_fixed_2232 d8_live_after_a17last_2232 (by decide)

theorem g29_live_after_balanced_2232 :
    scopeAfterBalancedQuotas2232 25 47 75 ∧ Cap scopeAfterBalancedQuotas2232 25 47 75 :=
  keep_balanced_fixed_2232 g29_live_after_a17last_2232 (by decide)

#print axioms band_live_after_balanced_2232
#print axioms d8_live_after_balanced_2232
#print axioms g29_live_after_balanced_2232

#print axioms balanced_117_696_814_live_p23_2232
#print axioms balanced_117_696_814_live_p22_2232
#print axioms balanced_117_696_814_hit_2232
#print axioms balanced_117_696_814_grid_2232
end RectangularH3.Backwards107

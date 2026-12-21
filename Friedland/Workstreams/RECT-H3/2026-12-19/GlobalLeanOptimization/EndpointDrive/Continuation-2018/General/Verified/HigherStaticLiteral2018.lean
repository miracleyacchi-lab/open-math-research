import OfficialAfterHigherStaticBudget2018

namespace RectangularH3.Backwards107

/-- An actual live point not covered by either of the 19:20 cuts.
No arithmetic approximation to Scope or Cap is used. -/
theorem higher_17_29_279_previous_live_2018 :
    Strict 17 29 279 ∧ scopeBeforeHigherStaticBudget2018 17 29 279 ∧
      Cap scopeBeforeHigherStaticBudget2018 17 29 279 := by
  have hcap (P : Scope) : Cap P 17 29 279 := fun _ _ => by decide +kernel
  have hr : expected 17 29 279 = 426 := by decide +kernel
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_,hcap _⟩
  norm_num [scopeBeforeHigherStaticBudget2018,scopeAfterHigherWideSqrt1828,higherWideSqrtHit1828,scopeAfterA17FifthD9AndD71104,case3aD7FixedRankHit1031,scopeAfterThirdWingA17FifthD91031,scopeAfterCase3aD9A17Fourth1031,case3aD9FixedRankHit1031,thirdWingA17FifthD9Hit1031,scopeAfterThirdWingA17Fourth1015,thirdWingA17FourthHit1015,scopeAfterCase3aTwoOddA17Third1000,sharedSpineCase3aTwoOddResidualHit1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,scopeAfterCase3aTwoAndHighInteger0941,sharedSpineCase3aHighIntegerHit0941,sharedSpineCase3aHighHit0848,scopeAfterCase3aTwoInteger0941,sharedSpineCase3aTwoIntegerHit0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,sharedSpineCase3aLowIntegerHit0925,scopeAfterThirdWingA17First0925,thirdWingA17SecondHit0925,thirdWingA17FirstHit0910,deficit,
    scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,afterHit,full,finiteNegative387HitNext,
    thirdMatchingResidueHitNext,thirdPencilHitNext,thirdSpareOwnerHitNext,sixOneActualHit,
    thirdG9PureHitNext,thirdArchiveBinaryHitNext,thirdWideNonFourHitNext,thirdDirectFourHitNext,
    thirdAllFourHitNext,thirdArchiveOutsideHitNext,archiveWingConstructiveHitNext,
    thirdWingG9PureHit2305,thirdWingThinA14FirstHit2329,thirdWingThinA14SecondHit2348,
    thirdWingThinA15FirstHit0004,thirdWingThinA15SecondHit0004,thirdWingThinA15ThirdHit0024,
    centeredSevenPairedHit0115,bandCheapHit0158,allPencilSpareHit0243,
    ShortPencil.Wide.Certified,ShortPencil.Wide.Gate,ShortPencil.Wide.slots,
    Packet.Multi.Spare.Slice,allBoundaryMatchingHit0702,Boundary.Matching.Covers,
    Boundary.Matching.Gate,Boundary.Matching.maxOwners,L,Upper]

theorem higher_17_29_279_new_hit_2018 : higherStaticBudgetHit2018 17 29 279 := by
  refine ⟨5,2,24,?_⟩
  decide +kernel

theorem higher_17_29_279_grid_2018 : GridSpan 17 29 279 426 := by
  exact valid_higher_static_budget_2018 higher_17_29_279_previous_live_2018.1
    higher_17_29_279_new_hit_2018

theorem not_new_band_hit_2018 : ¬higherStaticBudgetHit2018 13 13 95 := by
  rintro ⟨k,n,B,hk,hb,_,_,_,_,hE3,_,_,_,_,_⟩
  change 34 ≤ 3*B at hE3
  omega

theorem not_new_d8_hit_2018 : ¬higherStaticBudgetHit2018 13 38 375 := by
  rintro ⟨k,n,B,hk,hb,hp,_,_,hE2,_,_,_,_,_,_⟩
  change 2*B ≤ 57 at hE2
  omega

theorem not_new_g29_hit_2018 : ¬higherStaticBudgetHit2018 25 47 75 := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hEc,_⟩
  change 567 < 75 at hEc
  omega

#print axioms higher_17_29_279_previous_live_2018
#print axioms higher_17_29_279_new_hit_2018
#print axioms higher_17_29_279_grid_2018
#print axioms not_new_band_hit_2018
#print axioms not_new_d8_hit_2018
#print axioms not_new_g29_hit_2018
end RectangularH3.Backwards107

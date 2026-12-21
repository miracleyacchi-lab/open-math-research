import OfficialAfterCase3aTwoInteger0941

namespace RectangularH3.Backwards107

theorem case3a_two_13_27_295_live_0941 :
    scopeAfterCase3aLowIntegerCombined0925 13 27 295 ∧
    Cap scopeAfterCase3aLowIntegerCombined0925 13 27 295 ∧
    sharedSpineCase3aTwoIntegerHit0941 13 27 295 := by
  have hcap (P : Scope) : Cap P 13 27 295 := fun _ _ => by decide +kernel
  have hr : expected 13 27 295 = 311 := by decide
  refine ⟨?_,hcap _,by unfold sharedSpineCase3aTwoIntegerHit0941; decide +kernel⟩
  norm_num [scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,
    sharedSpineCase3aLowIntegerHit0925,deficit,
    scopeAfterThirdWingA17First0925,thirdWingA17SecondHit0925,thirdWingA17FirstHit0910,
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

#print axioms case3a_two_13_27_295_live_0941

end RectangularH3.Backwards107

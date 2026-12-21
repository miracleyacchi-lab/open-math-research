import OfficialAfterThirdWingA17First0910
import Case3aLowInteger0925

namespace RectangularH3.Backwards107

abbrev scopeAfterThirdWingA17First0925 := afterHit scopeBeforeCase3a0848 thirdWingA17FirstHit0910
abbrev scopeAfterCase3aLowInteger0925 := afterHit scopeAfterThirdWingA17First0925 sharedSpineCase3aLowIntegerHit0925

theorem valid_case3a_low_integer_0925 : Valid sharedSpineCase3aLowIntegerHit0925 := by
  intro a b c hs h
  exact case3a_low_integer_grid_0925 hs h

theorem official_after_case3a_low_integer_0925 : H3Exact ↔ Ends scopeAfterCase3aLowInteger0925 :=
  official_after_third_wing_a17_first_ends_0910.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_low_integer_0925)).trans all_iff_ends)

theorem case3a_low_integer_13_38_383_live_0925 :
    scopeAfterThirdWingA17First0925 13 38 383 ∧ Cap scopeAfterThirdWingA17First0925 13 38 383 ∧
    sharedSpineCase3aLowIntegerHit0925 13 38 383 := by
  have hcap (P : Scope) : Cap P 13 38 383 := fun _ _ => by decide +kernel
  have hfin : ¬ (13,38) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 13 38 383 = 438 := by decide
  refine ⟨?_,hcap _,by unfold sharedSpineCase3aLowIntegerHit0925; decide +kernel⟩
  norm_num [scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,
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

#print axioms valid_case3a_low_integer_0925
#print axioms official_after_case3a_low_integer_0925
#print axioms case3a_low_integer_13_38_383_live_0925

end RectangularH3.Backwards107

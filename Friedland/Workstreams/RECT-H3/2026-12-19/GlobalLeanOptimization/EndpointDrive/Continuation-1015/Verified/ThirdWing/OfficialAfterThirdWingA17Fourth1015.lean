import OfficialAfterA17ThirdAndCase3aTwoOdd1000
import ThirdWingThinA17Part03

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17FourthHit1015 : Scope := fun a b c =>
  a = 17 ∧ (b = 52 ∨ b = 53 ∨ b = 54) ∧ c = a+b+1

theorem valid_third_wing_a17_fourth_1015 : Valid thirdWingA17FourthHit1015 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_17_52_actual
  · subst b
    exact wing_thin_17_53_actual
  · subst b
    exact wing_thin_17_54_actual

abbrev scopeAfterThirdWingA17Fourth1015 :=
  afterHit scopeAfterCase3aTwoOddA17Third1000 thirdWingA17FourthHit1015

theorem official_after_third_wing_a17_fourth_1015 :
    H3Exact ↔ Ends scopeAfterThirdWingA17Fourth1015 :=
  official_after_a17_third_and_case3a_two_odd_1000.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_fourth_1015)).trans all_iff_ends)

#print axioms valid_third_wing_a17_fourth_1015
#print axioms official_after_third_wing_a17_fourth_1015

theorem wing_17_52_live1015 :
    scopeAfterCase3aTwoOddA17Third1000 17 52 70 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 17 52 70 := by
  have hcap (P : Scope) : Cap P 17 52 70 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,52) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 52 70 = 452 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 52 70 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 52 70 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 52 70 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  have hNoOdd : ¬ sharedSpineCase3aTwoOddResidualHit1000 17 52 70 := by
    unfold sharedSpineCase3aTwoOddResidualHit1000 sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoOddA17Third1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,hNoOdd,scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_52_live1015

theorem wing_17_53_live1015 :
    scopeAfterCase3aTwoOddA17Third1000 17 53 71 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 17 53 71 := by
  have hcap (P : Scope) : Cap P 17 53 71 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,53) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 53 71 = 461 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 53 71 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 53 71 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 53 71 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  have hNoOdd : ¬ sharedSpineCase3aTwoOddResidualHit1000 17 53 71 := by
    unfold sharedSpineCase3aTwoOddResidualHit1000 sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoOddA17Third1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,hNoOdd,scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_53_live1015

theorem wing_17_54_live1015 :
    scopeAfterCase3aTwoOddA17Third1000 17 54 72 ∧ Cap scopeAfterCase3aTwoOddA17Third1000 17 54 72 := by
  have hcap (P : Scope) : Cap P 17 54 72 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,54) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 54 72 = 469 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 54 72 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 54 72 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 54 72 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  have hNoOdd : ¬ sharedSpineCase3aTwoOddResidualHit1000 17 54 72 := by
    unfold sharedSpineCase3aTwoOddResidualHit1000 sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoOddA17Third1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,hNoOdd,scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_54_live1015

end RectangularH3.Backwards107

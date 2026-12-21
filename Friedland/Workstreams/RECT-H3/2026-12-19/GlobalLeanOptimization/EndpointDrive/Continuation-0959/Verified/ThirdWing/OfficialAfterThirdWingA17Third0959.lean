import OfficialAfterCase3aTwoAndHighInteger0941
import ThirdWingThinA17Part02

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17ThirdHit0959 : Scope := fun a b c =>
  a = 17 ∧ (b = 39 ∨ b = 50 ∨ b = 51) ∧ c = a+b+1

theorem valid_third_wing_a17_third_0959 : Valid thirdWingA17ThirdHit0959 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_17_39_actual
  · subst b
    exact wing_thin_17_50_actual
  · subst b
    exact wing_thin_17_51_actual

abbrev scopeAfterThirdWingA17Third0959 :=
  afterHit scopeAfterCase3aTwoAndHighInteger0941 thirdWingA17ThirdHit0959

theorem official_after_third_wing_a17_third_0959 :
    H3Exact ↔ Ends scopeAfterThirdWingA17Third0959 :=
  official_after_case3a_two_and_high_integer_0941.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_third_0959)).trans all_iff_ends)

#print axioms valid_third_wing_a17_third_0959
#print axioms official_after_third_wing_a17_third_0959

theorem wing_17_39_live0959 :
    scopeAfterCase3aTwoAndHighInteger0941 17 39 57 ∧ Cap scopeAfterCase3aTwoAndHighInteger0941 17 39 57 := by
  have hcap (P : Scope) : Cap P 17 39 57 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,39) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 39 57 = 341 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 39 57 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 39 57 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 39 57 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_39_live0959

theorem wing_17_50_live0959 :
    scopeAfterCase3aTwoAndHighInteger0941 17 50 68 ∧ Cap scopeAfterCase3aTwoAndHighInteger0941 17 50 68 := by
  have hcap (P : Scope) : Cap P 17 50 68 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,50) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 50 68 = 435 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 50 68 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 50 68 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 50 68 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_50_live0959

theorem wing_17_51_live0959 :
    scopeAfterCase3aTwoAndHighInteger0941 17 51 69 ∧ Cap scopeAfterCase3aTwoAndHighInteger0941 17 51 69 := by
  have hcap (P : Scope) : Cap P 17 51 69 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,51) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 51 69 = 444 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 17 51 69 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 17 51 69 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 17 51 69 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_51_live0959

end RectangularH3.Backwards107

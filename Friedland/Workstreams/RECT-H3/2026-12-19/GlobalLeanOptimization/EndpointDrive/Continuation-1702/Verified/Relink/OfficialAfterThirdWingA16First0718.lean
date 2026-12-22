import OfficialAfterAllBoundaryMatching0702
import ThirdWingThinA16Part00

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA16FirstHit0718 : Scope := fun a b c =>
  a = 16 ∧ (b = 32 ∨ b = 34 ∨ b = 35) ∧ c = a+b+1

theorem valid_third_wing_a16_first_0718 : Valid thirdWingA16FirstHit0718 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_16_32_actual
  · subst b
    exact wing_thin_16_34_actual
  · subst b
    exact wing_thin_16_35_actual

theorem wing_16_32_strictly_new_0718 :
    afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 16 32 49 := by
  have hcap (P : Scope) : Cap P 16 32 49 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,32) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 32 49 = 265 := by decide
  norm_num [scopeAfterAllPencilSpare0702,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_34_strictly_new_0718 :
    afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 16 34 51 := by
  have hcap (P : Scope) : Cap P 16 34 51 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,34) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 34 51 = 281 := by decide
  norm_num [scopeAfterAllPencilSpare0702,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_35_strictly_new_0718 :
    afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 16 35 52 := by
  have hcap (P : Scope) : Cap P 16 35 52 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,35) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 35 52 = 289 := by decide
  norm_num [scopeAfterAllPencilSpare0702,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem official_after_third_wing_a16_first_ends_0718 :
    H3Exact ↔ Ends (afterHit (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702)
      thirdWingA16FirstHit0718) :=
  official_after_all_boundary_matching_ends_0702.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a16_first_0718)).trans all_iff_ends)

#print axioms wing_16_32_strictly_new_0718
#print axioms wing_16_34_strictly_new_0718
#print axioms wing_16_35_strictly_new_0718
#print axioms valid_third_wing_a16_first_0718
#print axioms official_after_third_wing_a16_first_ends_0718
end RectangularH3.Backwards107

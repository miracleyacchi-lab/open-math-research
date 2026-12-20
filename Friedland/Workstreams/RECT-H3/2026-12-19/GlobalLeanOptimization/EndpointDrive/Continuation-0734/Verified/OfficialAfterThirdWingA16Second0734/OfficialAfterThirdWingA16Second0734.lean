import OfficialAfterThirdWingA16First0718
import ThirdWingThinA16Part01

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA16SecondHit0734 : Scope := fun a b c =>
  a = 16 ∧ (b = 36 ∨ b = 37 ∨ b = 38) ∧ c = a+b+1

theorem valid_third_wing_a16_second_0734 : Valid thirdWingA16SecondHit0734 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_16_36_actual
  · subst b
    exact wing_thin_16_37_actual
  · subst b
    exact wing_thin_16_38_actual

theorem wing_16_36_strictly_new_0734 :
    afterHit (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702) thirdWingA16FirstHit0718 16 36 53 := by
  have hcap (P : Scope) : Cap P 16 36 53 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,36) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 36 53 = 297 := by decide
  norm_num [scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_37_strictly_new_0734 :
    afterHit (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702) thirdWingA16FirstHit0718 16 37 54 := by
  have hcap (P : Scope) : Cap P 16 37 54 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,37) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 37 54 = 305 := by decide
  norm_num [scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_38_strictly_new_0734 :
    afterHit (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702) thirdWingA16FirstHit0718 16 38 55 := by
  have hcap (P : Scope) : Cap P 16 38 55 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,38) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 38 55 = 313 := by decide
  norm_num [scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

abbrev scopeAfterWingA16First0734 := afterHit
  (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702) thirdWingA16FirstHit0718

theorem official_after_third_wing_a16_second_ends_0734 :
    H3Exact ↔ Ends (afterHit scopeAfterWingA16First0734
      thirdWingA16SecondHit0734) :=
  official_after_third_wing_a16_first_ends_0718.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a16_second_0734)).trans all_iff_ends)

#print axioms wing_16_36_strictly_new_0734
#print axioms wing_16_37_strictly_new_0734
#print axioms wing_16_38_strictly_new_0734
#print axioms valid_third_wing_a16_second_0734
#print axioms official_after_third_wing_a16_second_ends_0734
end RectangularH3.Backwards107

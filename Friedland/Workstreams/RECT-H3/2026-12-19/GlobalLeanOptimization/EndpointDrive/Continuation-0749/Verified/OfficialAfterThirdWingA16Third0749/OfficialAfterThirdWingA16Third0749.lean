import OfficialAfterThirdWingA16Second0734
import ThirdWingThinA16Part02

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA16ThirdHit0749 : Scope := fun a b c =>
  a = 16 ∧ (b = 39 ∨ b = 40 ∨ b = 41) ∧ c = a+b+1

theorem valid_third_wing_a16_third_0749 : Valid thirdWingA16ThirdHit0749 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_16_39_actual
  · subst b
    exact wing_thin_16_40_actual
  · subst b
    exact wing_thin_16_41_actual

theorem wing_16_39_strictly_new_0749 :
    afterHit scopeAfterWingA16First0734 thirdWingA16SecondHit0734 16 39 56 := by
  have hcap (P : Scope) : Cap P 16 39 56 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,39) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 39 56 = 321 := by decide
  norm_num [scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_40_strictly_new_0749 :
    afterHit scopeAfterWingA16First0734 thirdWingA16SecondHit0734 16 40 57 := by
  have hcap (P : Scope) : Cap P 16 40 57 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,40) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 40 57 = 329 := by decide
  norm_num [scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_41_strictly_new_0749 :
    afterHit scopeAfterWingA16First0734 thirdWingA16SecondHit0734 16 41 58 := by
  have hcap (P : Scope) : Cap P 16 41 58 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,41) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 41 58 = 337 := by decide
  norm_num [scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

abbrev scopeAfterWingA16Second0749 := afterHit scopeAfterWingA16First0734 thirdWingA16SecondHit0734

theorem official_after_third_wing_a16_third_ends_0749 :
    H3Exact ↔ Ends (afterHit scopeAfterWingA16Second0749
      thirdWingA16ThirdHit0749) :=
  official_after_third_wing_a16_second_ends_0734.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a16_third_0749)).trans all_iff_ends)

#print axioms wing_16_39_strictly_new_0749
#print axioms wing_16_40_strictly_new_0749
#print axioms wing_16_41_strictly_new_0749
#print axioms valid_third_wing_a16_third_0749
#print axioms official_after_third_wing_a16_third_ends_0749
end RectangularH3.Backwards107

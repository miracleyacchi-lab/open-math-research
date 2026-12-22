import OfficialAfterThirdWingA16Fourth0808
import ThirdWingThinA16Part04

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA16FifthHit0828 : Scope := fun a b c =>
  a = 16 ∧ (b = 45 ∨ b = 46) ∧ c = a+b+1

theorem valid_third_wing_a16_fifth_0828 : Valid thirdWingA16FifthHit0828 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h, rfl⟩
  · subst b
    exact wing_thin_16_45_actual
  · subst b
    exact wing_thin_16_46_actual

theorem wing_16_45_strictly_new_0828 :
    afterHit scopeAfterWingA16Third0808 thirdWingA16FourthHit0808 16 45 62 := by
  have hcap (P : Scope) : Cap P 16 45 62 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,45) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 45 62 = 369 := by decide
  norm_num [scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_46_strictly_new_0828 :
    afterHit scopeAfterWingA16Third0808 thirdWingA16FourthHit0808 16 46 63 := by
  have hcap (P : Scope) : Cap P 16 46 63 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,46) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 46 63 = 377 := by decide
  norm_num [scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

abbrev scopeAfterWingA16Fourth0828 := afterHit scopeAfterWingA16Third0808 thirdWingA16FourthHit0808

theorem official_after_third_wing_a16_fifth_ends_0828 :
    H3Exact ↔ Ends (afterHit scopeAfterWingA16Fourth0828
      thirdWingA16FifthHit0828) :=
  official_after_third_wing_a16_fourth_ends_0808.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a16_fifth_0828)).trans all_iff_ends)

#print axioms wing_16_45_strictly_new_0828
#print axioms wing_16_46_strictly_new_0828
#print axioms valid_third_wing_a16_fifth_0828
#print axioms official_after_third_wing_a16_fifth_ends_0828
end RectangularH3.Backwards107

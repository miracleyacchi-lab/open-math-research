import OfficialAfterThirdWingA16Third0749
import ThirdWingThinA16Part03

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA16FourthHit0808 : Scope := fun a b c =>
  a = 16 ∧ (b = 42 ∨ b = 43 ∨ b = 44) ∧ c = a+b+1

theorem valid_third_wing_a16_fourth_0808 : Valid thirdWingA16FourthHit0808 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_16_42_actual
  · subst b
    exact wing_thin_16_43_actual
  · subst b
    exact wing_thin_16_44_actual

theorem wing_16_42_strictly_new_0808 :
    afterHit scopeAfterWingA16Second0749 thirdWingA16ThirdHit0749 16 42 59 := by
  have hcap (P : Scope) : Cap P 16 42 59 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,42) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 42 59 = 345 := by decide
  norm_num [scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_43_strictly_new_0808 :
    afterHit scopeAfterWingA16Second0749 thirdWingA16ThirdHit0749 16 43 60 := by
  have hcap (P : Scope) : Cap P 16 43 60 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,43) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 43 60 = 353 := by decide
  norm_num [scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem wing_16_44_strictly_new_0808 :
    afterHit scopeAfterWingA16Second0749 thirdWingA16ThirdHit0749 16 44 61 := by
  have hcap (P : Scope) : Cap P 16 44 61 := fun _ _ => by decide +kernel
  have hfin : ¬ (16,44) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 16 44 61 = 361 := by decide
  norm_num [scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

abbrev scopeAfterWingA16Third0808 := afterHit scopeAfterWingA16Second0749 thirdWingA16ThirdHit0749

theorem official_after_third_wing_a16_fourth_ends_0808 :
    H3Exact ↔ Ends (afterHit scopeAfterWingA16Third0808
      thirdWingA16FourthHit0808) :=
  official_after_third_wing_a16_third_ends_0749.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a16_fourth_0808)).trans all_iff_ends)

#print axioms wing_16_42_strictly_new_0808
#print axioms wing_16_43_strictly_new_0808
#print axioms wing_16_44_strictly_new_0808
#print axioms valid_third_wing_a16_fourth_0808
#print axioms official_after_third_wing_a16_fourth_ends_0808
end RectangularH3.Backwards107

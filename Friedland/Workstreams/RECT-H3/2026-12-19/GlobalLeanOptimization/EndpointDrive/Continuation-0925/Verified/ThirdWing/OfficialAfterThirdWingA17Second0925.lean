import OfficialAfterThirdWingA17First0910
import ThirdWingThinA17Part01

namespace RectangularH3.Backwards107
open EarlyTransport46

abbrev scopeAfterThirdWingA17First0925 := afterHit scopeBeforeCase3a0848 thirdWingA17FirstHit0910

def thirdWingA17SecondHit0925 : Scope := fun a b c =>
  a = 17 ∧ (b = 36 ∨ b = 37 ∨ b = 38) ∧ c = a+b+1

theorem valid_third_wing_a17_second_0925 : Valid thirdWingA17SecondHit0925 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_17_36_actual
  · subst b
    exact wing_thin_17_37_actual
  · subst b
    exact wing_thin_17_38_actual

theorem official_after_third_wing_a17_second_ends_0925 :
    H3Exact ↔ Ends (afterHit scopeAfterThirdWingA17First0925 thirdWingA17SecondHit0925) :=
  official_after_third_wing_a17_first_ends_0910.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_second_0925)).trans all_iff_ends)

#print axioms valid_third_wing_a17_second_0925
#print axioms official_after_third_wing_a17_second_ends_0925

theorem wing_17_36_live0925 :
    scopeAfterThirdWingA17First0925 17 36 54 ∧ Cap scopeAfterThirdWingA17First0925 17 36 54 := by
  have hcap (P : Scope) : Cap P 17 36 54 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,36) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 36 54 = 315 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_36_live0925

theorem wing_17_37_live0925 :
    scopeAfterThirdWingA17First0925 17 37 55 ∧ Cap scopeAfterThirdWingA17First0925 17 37 55 := by
  have hcap (P : Scope) : Cap P 17 37 55 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,37) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 37 55 = 324 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_37_live0925

theorem wing_17_38_live0925 :
    scopeAfterThirdWingA17First0925 17 38 56 ∧ Cap scopeAfterThirdWingA17First0925 17 38 56 := by
  have hcap (P : Scope) : Cap P 17 38 56 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,38) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 38 56 = 332 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_38_live0925

end RectangularH3.Backwards107

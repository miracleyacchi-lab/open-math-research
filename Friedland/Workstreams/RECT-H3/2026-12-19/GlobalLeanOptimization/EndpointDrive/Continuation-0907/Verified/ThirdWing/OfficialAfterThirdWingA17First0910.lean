import Case3aRootReduction0848
import ThirdWingThinA17Part00
namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17FirstHit0910 : Scope := fun a b c =>
  a = 17 ∧ (b = 28 ∨ b = 32 ∨ b = 34) ∧ c = a+b+1

theorem valid_third_wing_a17_first_0910 : Valid thirdWingA17FirstHit0910 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_17_28_actual
  · subst b
    exact wing_thin_17_32_actual
  · subst b
    exact wing_thin_17_34_actual

theorem official_after_third_wing_a17_first_ends_0910 :
    H3Exact ↔ Ends (afterHit scopeBeforeCase3a0848 thirdWingA17FirstHit0910) :=
  official_after_third_wing_a16_fifth_ends_0828.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_first_0910)).trans all_iff_ends)

#print axioms valid_third_wing_a17_first_0910
#print axioms official_after_third_wing_a17_first_ends_0910
end RectangularH3.Backwards107

namespace RectangularH3.Backwards107
open EarlyTransport46
theorem wing_17_28_live0910 :
    scopeBeforeCase3a0848 17 28 46 ∧ Cap scopeBeforeCase3a0848 17 28 46 := by
  have hcap (P : Scope) : Cap P 17 28 46 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,28) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 28 46 = 247 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_28_live0910

theorem wing_17_32_live0910 :
    scopeBeforeCase3a0848 17 32 50 ∧ Cap scopeBeforeCase3a0848 17 32 50 := by
  have hcap (P : Scope) : Cap P 17 32 50 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,32) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 32 50 = 281 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_32_live0910

theorem wing_17_34_live0910 :
    scopeBeforeCase3a0848 17 34 52 ∧ Cap scopeBeforeCase3a0848 17 34 52 := by
  have hcap (P : Scope) : Cap P 17 34 52 := fun _ _ => by decide +kernel
  have hfin : ¬ (17,34) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 17 34 52 = 298 := by decide
  refine ⟨?_, hcap _⟩
  norm_num [scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

#print axioms wing_17_34_live0910
end RectangularH3.Backwards107

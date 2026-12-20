import OfficialAfterAllPencilSpare0243

namespace RectangularH3.Backwards107

abbrev scopeAfterAllPencilSpare0702 : Scope := afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024) centeredSevenPairedHit0115) bandCheapHit0158) allPencilSpareHit0243

def allBoundaryMatchingHit0702 : Scope := Boundary.Matching.Covers

theorem all_boundary_matching_valid_0702 : Valid allBoundaryMatchingHit0702 := by
  intro a b c hs h
  exact Boundary.Matching.grid_of_cover hs h

theorem official_after_all_boundary_matching_ends_0702 :
    H3Exact ↔ Ends (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702) :=
  official_after_all_pencil_spare_ends_0243.trans
    ((all_iff_ends.symm.trans (afterHit_iff all_boundary_matching_valid_0702)).trans all_iff_ends)

theorem matching_13_14_35_in_previous_scope_0702 :
    scopeAfterAllPencilSpare0702 13 14 35 := by
  have hcap (P : Scope) : Cap P 13 14 35 := fun _ _ => by decide +kernel
  have hr : expected 13 14 35 = 107 := by decide
  norm_num [scopeAfterAllPencilSpare0702,hcap,hr,afterHit,full,finiteNegative387HitNext,thirdMatchingResidueHitNext,thirdPencilHitNext,thirdSpareOwnerHitNext,sixOneActualHit,thirdG9PureHitNext,thirdArchiveBinaryHitNext,thirdWideNonFourHitNext,thirdDirectFourHitNext,thirdAllFourHitNext,thirdArchiveOutsideHitNext,archiveWingConstructiveHitNext,thirdWingG9PureHit2305,thirdWingThinA14FirstHit2329,thirdWingThinA14SecondHit2348,thirdWingThinA15FirstHit0004,thirdWingThinA15SecondHit0004,thirdWingThinA15ThirdHit0024,centeredSevenPairedHit0115,bandCheapHit0158,allPencilSpareHit0243,ShortPencil.Wide.Certified,ShortPencil.Wide.Gate,ShortPencil.Wide.slots,Packet.Multi.Spare.Slice,L,Upper]

theorem matching_13_14_35_grid_0702 : GridSpan 13 14 35 107 := by
  have h : allBoundaryMatchingHit0702 13 14 35 := by
    unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers Boundary.Matching.Gate
    left
    unfold Boundary.Matching.maxOwners L
    decide
  have hs : Strict 13 14 35 := by constructor <;> decide
  have hg := all_boundary_matching_valid_0702 hs h
  have hr : expected 13 14 35 = 107 := by decide
  change GridSpan 13 14 35 (expected 13 14 35) at hg
  rwa [hr] at hg

#print axioms all_boundary_matching_valid_0702
#print axioms official_after_all_boundary_matching_ends_0702
#print axioms matching_13_14_35_in_previous_scope_0702
#print axioms matching_13_14_35_grid_0702
end RectangularH3.Backwards107

import OfficialAfterA17FifthD9AndD71104

namespace RectangularH3.Backwards107
open scoped Nat

/-- The endpoint belongs to the actual remaining scope; this is not GridSpan. -/
theorem g29_pilot_live_1703 :
    Strict 25 47 75 ∧ scopeAfterA17FifthD9AndD71104 25 47 75 ∧
      Cap scopeAfterA17FifthD9AndD71104 25 47 75 := by
  have hcap (P : Scope) : Cap P 25 47 75 := fun _ _ => by decide +kernel
  have hfin : ¬ (25,47) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 25 47 75 = 608 := by decide
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_,hcap _⟩
  norm_num [scopeAfterA17FifthD9AndD71104,case3aD7FixedRankHit1031,scopeAfterThirdWingA17FifthD91031,scopeAfterCase3aD9A17Fourth1031,case3aD9FixedRankHit1031,thirdWingA17FifthD9Hit1031,scopeAfterThirdWingA17Fourth1015,thirdWingA17FourthHit1015,scopeAfterCase3aTwoOddA17Third1000,sharedSpineCase3aTwoOddResidualHit1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,scopeAfterCase3aTwoAndHighInteger0941,sharedSpineCase3aHighIntegerHit0941,sharedSpineCase3aHighHit0848,scopeAfterCase3aTwoInteger0941,sharedSpineCase3aTwoIntegerHit0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,sharedSpineCase3aLowIntegerHit0925,scopeAfterThirdWingA17First0925,thirdWingA17SecondHit0925,thirdWingA17FirstHit0910,deficit,
    scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
    thirdMatchingResidueHitNext,thirdPencilHitNext,thirdSpareOwnerHitNext,sixOneActualHit,
    thirdG9PureHitNext,thirdArchiveBinaryHitNext,thirdWideNonFourHitNext,thirdDirectFourHitNext,
    thirdAllFourHitNext,thirdArchiveOutsideHitNext,archiveWingConstructiveHitNext,
    thirdWingG9PureHit2305,thirdWingThinA14FirstHit2329,thirdWingThinA14SecondHit2348,
    thirdWingThinA15FirstHit0004,thirdWingThinA15SecondHit0004,thirdWingThinA15ThirdHit0024,
    centeredSevenPairedHit0115,bandCheapHit0158,allPencilSpareHit0243,
    ShortPencil.Wide.Certified,ShortPencil.Wide.Gate,ShortPencil.Wide.slots,
    Packet.Multi.Spare.Slice,allBoundaryMatchingHit0702,Boundary.Matching.Covers,
    Boundary.Matching.Gate,Boundary.Matching.maxOwners,L,Upper]

/-- Transport within critical rank 608 introduces no additional c. -/
theorem g29_fixed_rank_iff_1703 (c : ℕ) : expected 25 47 c = 608 ↔ c = 75 := by
  let d := 72+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 25 47 c ≤ 607 ↔ 1175*c ≤ d*607 := by
    change 1175*c ⌈/⌉ d ≤ 607 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 25 47 c ≤ 608 ↔ 1175*c ≤ d*608 := by
    change 1175*c ⌈/⌉ d ≤ 608 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

/-- Exact unmet obligation at the current root, not a witness. -/
theorem g29_goal_of_current_ends_1703
    (h : Ends scopeAfterA17FifthD9AndD71104) : GridSpan 25 47 75 608 := by
  obtain ⟨hs, hp, hc⟩ := g29_pilot_live_1703
  have hh := h 25 47 75 hs hp hc
  exact ((g29_fixed_rank_iff_1703 75).2 rfl) ▸ hh

#print axioms g29_pilot_live_1703
#print axioms g29_fixed_rank_iff_1703
#print axioms g29_goal_of_current_ends_1703
end RectangularH3.Backwards107

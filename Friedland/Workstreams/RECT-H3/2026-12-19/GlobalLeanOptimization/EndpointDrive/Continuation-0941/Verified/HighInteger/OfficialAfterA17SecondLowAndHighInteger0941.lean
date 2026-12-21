import OfficialAfterA17SecondAndCase3aLowInteger0925

namespace RectangularH3.Backwards107

/-- The high Case 3a hit intersected with the exact slack condition of the
accepted integer construction. This does not assert the rest of Case 3a. -/
def sharedSpineCase3aHighIntegerHit0941 (a b c : ℕ) : Prop :=
  sharedSpineCase3aHighHit0848 a b c ∧
    (expected a b c-c)*(L a b%(deficit a b c-L a b)) ≤
      expected a b c*L a b-deficit a b c*c

theorem valid_case3a_high_integer_0941 : Valid sharedSpineCase3aHighIntegerHit0941 := by
  intro a b c hs hh
  obtain ⟨⟨ha, hlo, hhalf⟩, hσ⟩ := hh
  let d := deficit a b c-L a b
  have hE : deficit a b c = L a b+d := by dsimp [d]; omega
  have h3 : 3 ≤ d := by dsimp [d]; omega
  have h2 : 2*d ≤ L a b := by
    dsimp [d]
    unfold L at *
    omega
  exact AxisGraph.strict_remainder hs h3 hE h2 hσ

abbrev scopeAfterCase3aHighInteger0941 :=
  afterHit scopeAfterCase3aLowIntegerCombined0925 sharedSpineCase3aHighIntegerHit0941

theorem official_after_a17_second_low_and_high_integer_0941 :
    H3Exact ↔ Ends scopeAfterCase3aHighInteger0941 :=
  official_after_a17_second_and_case3a_low_integer_0925.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_integer_0941)).trans all_iff_ends)

open EarlyTransport46 in
theorem case3a_high_integer_13_44_421_live0941 :
    scopeAfterCase3aLowIntegerCombined0925 13 44 421 ∧
      Cap scopeAfterCase3aLowIntegerCombined0925 13 44 421 ∧ Strict 13 44 421 ∧
      sharedSpineCase3aHighIntegerHit0941 13 44 421 ∧ GridSpan 13 44 421 506 := by
  have hcap (P : Scope) : Cap P 13 44 421 := fun _ _ => by decide +kernel
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 13 44 421 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hr : expected 13 44 421 = 506 := by decide +kernel
  have hs : Strict 13 44 421 := ⟨by decide, by decide, by decide, by decide⟩
  have hh : sharedSpineCase3aHighIntegerHit0941 13 44 421 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  have hg := valid_case3a_high_integer_0941 hs hh
  refine ⟨?_, hcap _, hs, hh, ?_⟩
  · norm_num [scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,afterHit,full,finiteNegative387HitNext,
      thirdMatchingResidueHitNext,thirdPencilHitNext,thirdSpareOwnerHitNext,sixOneActualHit,
      thirdG9PureHitNext,thirdArchiveBinaryHitNext,thirdWideNonFourHitNext,thirdDirectFourHitNext,
      thirdAllFourHitNext,thirdArchiveOutsideHitNext,archiveWingConstructiveHitNext,
      thirdWingG9PureHit2305,thirdWingThinA14FirstHit2329,thirdWingThinA14SecondHit2348,
      thirdWingThinA15FirstHit0004,thirdWingThinA15SecondHit0004,thirdWingThinA15ThirdHit0024,
      centeredSevenPairedHit0115,bandCheapHit0158,allPencilSpareHit0243,
      ShortPencil.Wide.Certified,ShortPencil.Wide.Gate,ShortPencil.Wide.slots,
      Packet.Multi.Spare.Slice,allBoundaryMatchingHit0702,Boundary.Matching.Covers,
      Boundary.Matching.Gate,Boundary.Matching.maxOwners,L,Upper]
  · change GridSpan 13 44 421 (expected 13 44 421) at hg
    simpa only [hr] using hg

#print axioms valid_case3a_high_integer_0941
#print axioms official_after_a17_second_low_and_high_integer_0941
#print axioms case3a_high_integer_13_44_421_live0941
end RectangularH3.Backwards107

import OfficialAfterA17FifthD9AndD71104
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat BigOperators

theorem case3a_high_width_min_1139 {a b c : ℕ} (hh : sharedSpineCase3aHighHit0848 a b c) :
    13 ≤ a ∧ 2*a+16 ≤ b := by
  obtain ⟨ha, hL, hhalf⟩ := hh
  unfold L at hL
  exact ⟨ha,by omega⟩

theorem case3a_d10_13_42_rank_iff_1139 (c : ℕ) :
    expected 13 42 c = 483 ↔ 403 ≤ c ∧ c ≤ 406 := by
  let d := 55+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 13 42 c ≤ 482 ↔ 546*c ≤ d*482 := by
    change 546*c ⌈/⌉ d ≤ 482 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 13 42 c ≤ 483 ↔ 546*c ≤ d*483 := by
    change 546*c ⌈/⌉ d ≤ 483 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

theorem case3a_high_13_42_window_1139 (c : ℕ) :
    sharedSpineCase3aHighHit0848 13 42 c ↔ 403 ≤ c ∧ c ≤ 406 := by
  rw [← case3a_d10_13_42_rank_iff_1139]
  change 13 ≤ 13 ∧ 53+10 ≤ 546-expected 13 42 c ∧
    2*(546-expected 13 42 c) ≤ 3*42 ↔ _
  omega

private theorem d10_live_at_fourth :
    scopeAfterThirdWingA17Fourth1015 13 42 406 ∧ Cap scopeAfterThirdWingA17Fourth1015 13 42 406 := by
  have hcap (P : Scope) : Cap P 13 42 406 := fun _ _ => by decide +kernel
  have hfin : ¬ (13,42) ∈ RectangularH3.ThirdGapRecovered.historicalNegative := by decide +kernel
  have hr : expected 13 42 406 = 483 := by decide
  have hNoLow : ¬ sharedSpineCase3aLowIntegerHit0925 13 42 406 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hNoTwo : ¬ sharedSpineCase3aTwoIntegerHit0941 13 42 406 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hNoHigh : ¬ sharedSpineCase3aHighIntegerHit0941 13 42 406 := by
    unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel
  have hNoOdd : ¬ sharedSpineCase3aTwoOddResidualHit1000 13 42 406 := by
    unfold sharedSpineCase3aTwoOddResidualHit1000 sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  refine ⟨?_, hcap _⟩
  norm_num [scopeAfterThirdWingA17Fourth1015,thirdWingA17FourthHit1015,scopeAfterCase3aTwoOddA17Third1000,scopeAfterThirdWingA17Third0959,thirdWingA17ThirdHit0959,hNoOdd,scopeAfterCase3aTwoAndHighInteger0941,scopeAfterCase3aTwoInteger0941,scopeAfterCase3aLowIntegerCombined0925,scopeBeforeCase3aLowIntegerCombined0925,thirdWingA17SecondHit0925,hNoLow,hNoTwo,hNoHigh,scopeAfterThirdWingA17First0925,thirdWingA17FirstHit0910,scopeBeforeCase3a0848,thirdWingA16FifthHit0828,scopeAfterWingA16Fourth0828,scopeAfterWingA16Third0808,thirdWingA16FourthHit0808,scopeAfterWingA16Second0749,thirdWingA16ThirdHit0749,scopeAfterWingA16First0734,scopeAfterAllPencilSpare0702,thirdWingA16FirstHit0718,thirdWingA16SecondHit0734,hcap,hr,hfin,afterHit,full,finiteNegative387HitNext,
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

theorem case3a_d10_406_live_after_d7_1139 :
    Strict 13 42 406 ∧ scopeAfterA17FifthD9AndD71104 13 42 406 ∧
    Cap scopeAfterA17FifthD9AndD71104 13 42 406 ∧
    sharedSpineCase3aHighHit0848 13 42 406 ∧
    ¬ sharedSpineCase3aHighIntegerHit0941 13 42 406 := by
  have hcap (P : Scope) : Cap P 13 42 406 := fun _ _ => by decide +kernel
  have h9 : ¬ case3aD9FixedRankHit1031 13 42 406 :=
    fun h => (by decide : (42 : ℕ) ≠ 40) h.2.1
  have h5 : ¬ thirdWingA17FifthD9Hit1031 13 42 406 :=
    fun h => (by decide : (13 : ℕ) ≠ 17) h.1
  have h7 : ¬ case3aD7FixedRankHit1031 13 42 406 :=
    fun h => (by decide : (42 : ℕ) ≠ 36) h.2.1
  have p9 : scopeAfterCase3aD9A17Fourth1031 13 42 406 :=
    ⟨d10_live_at_fourth.1,d10_live_at_fourth.2,h9⟩
  have p5 : scopeAfterThirdWingA17FifthD91031 13 42 406 :=
    ⟨p9,hcap _,h5⟩
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,⟨p5,hcap _,h7⟩,hcap _,?_,?_⟩
  · exact (case3a_high_13_42_window_1139 406).mpr ⟨by decide,by decide⟩
  · unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848
    decide +kernel

/-- The necessary row-count budget summed across the 11 colors of a single
disjoint marked group cannot beat 21 owner labels per four donors at b=42. -/
theorem case3a_d10_disjoint_group_bound_1139 (d o : ℕ)
    (hm : d+o≤42) (hr : 10*(d+o)≤63*d) : 4*o≤21*d := by
  by_cases hd : 7 ≤ d
  · omega
  · have hd' : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
    rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem case3a_d10_no_disjoint_row_budget_1139 {ι : Type} [Fintype ι]
    (D O : ι → ℕ) (hD : ∑ i,D i = 77) (hO : ∑ i,O i = 406)
    (hm : ∀ i,D i+O i≤42) (hr : ∀ i,10*(D i+O i)≤63*D i) : False := by
  have ht : (∑ i,4*O i) ≤ ∑ i,21*D i := Finset.sum_le_sum
    fun i _ => case3a_d10_disjoint_group_bound_1139 (D i) (O i) (hm i) (hr i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hD, hO] at ht
  omega

#print axioms case3a_high_width_min_1139
#print axioms case3a_high_13_42_window_1139
#print axioms case3a_d10_406_live_after_d7_1139
#print axioms case3a_d10_no_disjoint_row_budget_1139
end RectangularH3.Backwards107

module
public import ModularRecentCuts1140
@[expose] public section
namespace RectangularH3.Backwards107

/-- A flag distinguishes proof witnesses already ported from the exact
remaining Valid obligations. It never drops a hit from the original Scope. -/
def splitHitFlags1140 : List Scope → List Bool → List Scope × List Scope
  | [], _ => ([], [])
  | h::hs, [] => ([], h::hs)
  | h::hs, true::bs =>
      let p := splitHitFlags1140 hs bs
      (h::p.1,p.2)
  | h::hs, false::bs =>
      let p := splitHitFlags1140 hs bs
      (p.1,h::p.2)

theorem splitHitFlags_mem1140 (hits : List Scope) (bs : List Bool) {H : Scope}
    (h : H ∈ hits) :
    H ∈ (splitHitFlags1140 hits bs).1 ∨ H ∈ (splitHitFlags1140 hits bs).2 := by
  induction hits generalizing bs with
  | nil => simp at h
  | cons J rest ih =>
    cases bs with
    | nil => exact Or.inr h
    | cons b tail =>
      rcases List.mem_cons.mp h with he | hr
      · subst J
        cases b <;> simp [splitHitFlags1140]
      · obtain hp | hp := ih tail hr
        · cases b
          · exact Or.inl hp
          · exact Or.inl (List.mem_cons_of_mem _ hp)
        · cases b
          · exact Or.inr (List.mem_cons_of_mem _ hp)
          · exact Or.inr hp

theorem foldEnds_of_valids1140 (hits : List Scope) (P : Scope)
    (hv : ∀ H ∈ hits, Valid H) : Ends P ↔ Ends (hits.foldl afterHit P) := by
  induction hits generalizing P with
  | nil => rfl
  | cons J rest ih =>
    have hJ : Valid J := @hv J List.mem_cons_self
    have hr : ∀ H ∈ rest, Valid H := fun H hH => @hv H (List.mem_cons_of_mem J hH)
    change Ends P ↔ Ends (rest.foldl afterHit (afterHit P J))
    exact ((all_iff_ends.symm.trans (afterHit_iff hJ)).trans all_iff_ends).trans (ih (afterHit P J) hr)

def p47PortedValidList1140 : List Scope := [
  higherWideSqrtHit1828,
  sharedSpineCase3aHighHit0848,
  higherStaticBudgetHit2018,
  fourFirstExcessHit0933,
  fiveFirstExcessHit1015,
  fourFirstExcessShortHit1015,
  generalFirstExcessHit1015,
  generalFirstExcessShortHit1015,
  generalFirstExcessAllHit1059,
  balancedVariableHit1059,
  five510Hit1059
]

def p47UnportedValidList1140 : List Scope := [
  finiteNegative387HitNext,
  thirdMatchingResidueHitNext,
  thirdPencilHitNext,
  thirdSpareOwnerHitNext,
  sixOneActualHit,
  thirdG9PureHitNext,
  thirdArchiveBinaryHitNext,
  thirdWideNonFourHitNext,
  thirdDirectFourHitNext,
  thirdAllFourHitNext,
  thirdArchiveOutsideHitNext,
  archiveWingConstructiveHitNext,
  thirdWingG9PureHit2305,
  thirdWingThinA14FirstHit2329,
  thirdWingThinA14SecondHit2348,
  thirdWingThinA15FirstHit0004,
  thirdWingThinA15SecondHit0004,
  thirdWingThinA15ThirdHit0024,
  centeredSevenPairedHit0115,
  bandCheapHit0158,
  allPencilSpareHit0243,
  allBoundaryMatchingHit0702,
  thirdWingA16FirstHit0718,
  thirdWingA16SecondHit0734,
  thirdWingA16ThirdHit0749,
  thirdWingA16FourthHit0808,
  thirdWingA16FifthHit0828,
  thirdWingA17FirstHit0910,
  thirdWingA17SecondHit0925,
  sharedSpineCase3aLowIntegerHit0925,
  sharedSpineCase3aTwoIntegerHit0941,
  sharedSpineCase3aHighIntegerHit0941,
  thirdWingA17ThirdHit0959,
  sharedSpineCase3aTwoOddResidualHit1000,
  thirdWingA17FourthHit1015,
  case3aD9FixedRankHit1031,
  thirdWingA17FifthD9Hit1031,
  case3aD7FixedRankHit1031,
  wingA17Next5Hit2018,
  wingA17Next6Hit2018,
  wingA17LastHit2232,
  balancedQuotaHit2232,
  d8PaperHit2232,
  adaptiveBalancedQuotaHit2258,
  secondActualHit2258,
  remainderActualHit2258,
  smallSecondActualHit2320,
  oddPencilActualHit2320,
  mixedPencilActualHit2342,
  d2Literal458Hit2342,
  d2FirstPressureHit0005,
  d2SixElevenHit0005,
  fixedBandHit0027,
  fixedG29Hit0203,
  fixedD242566Hit0203,
  fixedD242772Hit0203,
  thirdG9EvenWideHitP371300,
  thirdG9OddWideHit1444,
  thirdG9MixedHit1702,
  centered157Hit1818,
  centeredPureQuotaPairHit1858,
  evenPureQuotaHit1858,
  pureNumericRosterHit1858,
  firstAxis447Hit1858,
  firstAxis469Hit2033,
  firstAxis7ShortShiftHit2033,
  evenShortShiftHit2033,
  evenT2ShiftHit2113,
  firstAxis556Hit2113,
  odd7ShortShiftHit2113,
  firstAxis9BelowSplitHit2113,
  firstAxis10BelowSplitHit2113,
  belowQSymbolicHit2159,
  odd6ShortShiftHit2159,
  oddShortTailHit2159,
  oddFourShortShiftHit2159,
  fourShortShiftHit2253,
  belowTwoSymbolicHit2253,
  odd5ShortShiftHit2253,
  belowThree15Hit2333,
  oddT2Residual6713Hit2253,
  oddSevenT4Hit2333,
  firstAxis557Hit0058,
  evenSmallShortHit0058,
  evenOwnerTwoAltHit0143,
  lowerOddBoundaryHit0225,
  noncyclic7914Hit0258,
  cyclicShiftNativeHit0338,
  activePermutationHit0338,
  activeGroupedHit0411,
  fiveBottomOddHit0411,
  fiveBottomEvenHit0411,
  fiveGapTwoOddHit0534,
  thirdG9FullRankTopHit0615,
  fiveGapTwoEvenHit0615,
  seven7717Hit0711,
  five1014Hit0812,
  five1216Hit0853,
  five812Hit0853
]

def p47PortFlags1140 : List Bool := [
  false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true
]

theorem p47_exact_Valid_split1140 :
    splitHitFlags1140 p47ActualCutList1059 p47PortFlags1140 =
      (p47PortedValidList1140, p47UnportedValidList1140) := rfl

theorem p47_ported_valids1140 :
    ∀ H ∈ p47PortedValidList1140, Valid H := by
  unfold p47PortedValidList1140
  exact List.forall_mem_cons.mpr ⟨@valid_higher_wide_sqrt_1828, List.forall_mem_cons.mpr ⟨@valid_case3a_high_split_minimum_0925, List.forall_mem_cons.mpr ⟨@valid_higher_static_budget_2018, List.forall_mem_cons.mpr ⟨@modular_valid_four_first_excess1140, List.forall_mem_cons.mpr ⟨@modular_valid_five_first_excess1140, List.forall_mem_cons.mpr ⟨@modular_valid_four_first_excess_short1140, List.forall_mem_cons.mpr ⟨@modular_valid_general_first_excess1140, List.forall_mem_cons.mpr ⟨@valid_general_first_excess_short1015, List.forall_mem_cons.mpr ⟨@valid_general_first_excess_all1059, List.forall_mem_cons.mpr ⟨@valid_balanced_variable1059, List.forall_mem_cons.mpr ⟨@valid_five510_1059, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem modular_p47_official_after_mixed_of_remaining_valids1140
    (hv : ∀ H ∈ p47UnportedValidList1140, Valid H) :
    H3Exact ↔ Ends (afterHit scopeAfterFive5101059 mixedShortHit0853) := by
  have ha : ∀ H ∈ p47ActualCutList1059, Valid H := by
    intro H hH
    have hs := splitHitFlags_mem1140 p47ActualCutList1059 p47PortFlags1140 hH
    rw [p47_exact_Valid_split1140] at hs
    rcases hs with hp | hu
    · exact @p47_ported_valids1140 H hp
    · exact @hv H hu
  have hroot : H3Exact ↔ Ends scopeAfterFive5101059 := by
    rw [p47_scope_exact_fold1059]
    exact official_iff_ends.trans (foldEnds_of_valids1140 p47ActualCutList1059 full ha)
  exact hroot.trans (modular_mixed_cut1059 scopeAfterFive5101059)
#print axioms p47_exact_Valid_split1140
#print axioms p47_ported_valids1140
#print axioms modular_p47_official_after_mixed_of_remaining_valids1140
end RectangularH3.Backwards107

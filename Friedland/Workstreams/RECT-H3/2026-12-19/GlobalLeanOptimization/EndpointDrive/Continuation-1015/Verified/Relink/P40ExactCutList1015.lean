import P40ScopeOnly1015G06
namespace RectangularH3.Backwards107

/-- The 103 actual P40 hits in original ancestor order. This is not a new
scope or a list of approximate arithmetic conditions. -/
def p40ActualCutList1015 : List Scope := [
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
  higherWideSqrtHit1828,
  sharedSpineCase3aHighHit0848,
  higherStaticBudgetHit2018,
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
  five812Hit0853,
  fourFirstExcessHit0933]

theorem p40_scope_exact_fold1015 :
    scopeAfterFourFirstExcess0933 = p40ActualCutList1015.foldl afterHit full := by
  rfl

theorem all_scope_fold_no_hit1015 {a b c : Nat} (hits : List Scope) (P : Scope)
    (hp : (hits.foldl afterHit P) a b c) :
    P a b c ∧ ∀ H ∈ hits, ¬ H a b c := by
  induction hits generalizing P with
  | nil => exact ⟨hp, by simp⟩
  | cons H rest ih =>
    change (rest.foldl afterHit (afterHit P H)) a b c at hp
    obtain ⟨hprev, hrest⟩ := ih _ hp
    refine ⟨hprev.1, ?_⟩
    intro J hj
    rcases List.mem_cons.mp hj with hEq | hmem
    · subst J
      exact hprev.2.2
    · exact hrest J hmem

theorem all_scope_fold_iff_full_cap1015 {a b c : Nat}
    (hc : Cap full a b c) (hits : List Scope) (P : Scope) :
    (hits.foldl afterHit P) a b c ↔ P a b c ∧ ∀ H ∈ hits, ¬ H a b c := by
  constructor
  · exact all_scope_fold_no_hit1015 hits P
  · induction hits generalizing P with
    | nil =>
      intro h
      exact h.1
    | cons H rest ih =>
      intro h
      change (rest.foldl afterHit (afterHit P H)) a b c
      apply (ih (afterHit P H))
      refine ⟨⟨h.1, ?_, h.2 H (by simp)⟩, ?_⟩
      · intro hu _
        exact hc hu trivial
      · intro J hj
        exact h.2 J (List.mem_cons_of_mem H hj)

theorem p40_scope_no_hit1015 {a b c : Nat}
    (hp : scopeAfterFourFirstExcess0933 a b c) :
    ∀ H ∈ p40ActualCutList1015, ¬ H a b c := by
  rw [p40_scope_exact_fold1015] at hp
  exact (all_scope_fold_no_hit1015 p40ActualCutList1015 full hp).2

theorem p40_scope_iff_full_cap_no_hit1015 {a b c : Nat}
    (hc : Cap full a b c) :
    scopeAfterFourFirstExcess0933 a b c ↔
      ∀ H ∈ p40ActualCutList1015, ¬ H a b c := by
  rw [p40_scope_exact_fold1015, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial, h⟩⟩

#print axioms p40_scope_exact_fold1015
#print axioms p40_scope_no_hit1015
#print axioms p40_scope_iff_full_cap_no_hit1015
end RectangularH3.Backwards107

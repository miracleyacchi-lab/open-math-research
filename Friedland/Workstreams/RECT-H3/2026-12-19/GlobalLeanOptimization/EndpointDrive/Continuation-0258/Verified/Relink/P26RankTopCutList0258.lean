import RankTopCutList0258
import LowerOddBoundaryCutP250225

namespace RectangularH3.Backwards107

/-- The actual original chain expanded as the ordered 89 accepted Hit predicates. -/
def p26OrderedHits0258 : List Scope :=
  [finiteNegative387HitNext,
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
   lowerOddBoundaryHit0225]

theorem p26_cut_list_readback0258 :
    p26OrderedHits0258.foldl afterHit full = scopeAfterLowerOddBoundary0225 := by rfl

theorem p26_rank_top_scope_exact0258 {a b c r : Nat} (hs : Strict a b c)
    (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterLowerOddBoundary0225 a b c ∧ Cap scopeAfterLowerOddBoundary0225 a b c) ↔
      ∀ hit ∈ p26OrderedHits0258, ¬hit a b c := by
  have hfold := rank_top_foldl_scope_iff0258 hs hr hE hc htop full p26OrderedHits0258
  rw [p26_cut_list_readback0258] at hfold
  have hCap := rank_top_cap_any0225 hs hr hE hc htop scopeAfterLowerOddBoundary0225
  simpa [hCap,full] using hfold

#print axioms p26_cut_list_readback0258
#print axioms p26_rank_top_scope_exact0258
end RectangularH3.Backwards107

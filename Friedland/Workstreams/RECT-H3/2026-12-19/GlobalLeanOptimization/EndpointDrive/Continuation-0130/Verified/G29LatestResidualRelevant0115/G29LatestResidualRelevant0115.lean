import OfficialAfterCenteredSevenWidths0115

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- The exact residual scope from the pinned 00:24 official equivalence. -/
def g29LatestResidual0024 : Scope :=
  afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024

theorem g29_fixed_rank_0024 : expected 25 47 75 = 608 := by decide

theorem g29_fixed_strict_0024 : Strict 25 47 75 := by constructor <;> decide

/-- No equal-critical-rank successor at c=76, for any scope. -/
theorem g29_fixed_cap_0024 (P : Scope) : Cap P 25 47 75 := by
  intro _ _
  decide

private theorem keep_g29 {P hit : Scope}
    (h : P 25 47 75) (hn : ¬ hit 25 47 75) :
    afterHit P hit 25 47 75 :=
  ⟨h,g29_fixed_cap_0024 P,hn⟩

private theorem not_third_g29 : ¬ (75 : Nat) = 25+47+1 := by decide

theorem g29_fixed_still_residual_0024 : g29LatestResidual0024 25 47 75 := by
  unfold g29LatestResidual0024
  refine keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (keep_g29 (trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=6) h.1
  · unfold thirdG9PureHitNext; decide
  · unfold thirdArchiveBinaryHitNext; decide
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => (by decide : ¬ (25 : Nat) ≤ 24) h.1.2.1
  · exact fun h => not_third_g29 h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=14) h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=14) h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=15) h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=15) h.1
  · exact fun h => (by decide : ¬ (25 : Nat)=15) h.1

theorem g29_fixed_still_residual_0115 :
    afterHit g29LatestResidual0024 centeredSevenPairedHit0115 25 47 75 :=
  keep_g29 g29_fixed_still_residual_0024 (by unfold centeredSevenPairedHit0115; decide)

theorem g29_fixed_required_by_latest_endpoint_0115
    (h : Ends (afterHit g29LatestResidual0024 centeredSevenPairedHit0115)) :
    GridSpan 25 47 75 608 := by
  rw [← g29_fixed_rank_0024]
  exact h 25 47 75 g29_fixed_strict_0024 g29_fixed_still_residual_0115
    (g29_fixed_cap_0024 _)

#print axioms g29_fixed_still_residual_0115
#print axioms g29_fixed_required_by_latest_endpoint_0115
end RectangularH3.Backwards107

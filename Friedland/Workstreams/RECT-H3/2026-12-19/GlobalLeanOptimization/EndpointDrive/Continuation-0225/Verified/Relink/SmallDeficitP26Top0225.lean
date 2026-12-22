import SmallDeficitP25TopR20225
import LowerOddBoundaryCutP250225

namespace RectangularH3.Backwards107

def p26Guard0225 (a b c : Nat) : Prop :=
  scopeAfterLowerOddBoundary0225 a b c ∧ Cap scopeAfterLowerOddBoundary0225 a b c

theorem rank_step_recovery_p26_0225 : RankStepRecovery0225 scopeAfterLowerOddBoundary0225 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p25_0225 valid_lower_odd_boundary0225

/-- Same geometrical obligation, indexed once by rank rather than all live
    points of its interval. Excluded arithmetic tops are recovered from the
    actual accepted cut history, never from H3Exact or Ends. -/
theorem small_deficit_p26_iff_rank_top0225 :
    (∀ {a b c : Nat}, Strict a b c → p26Guard0225 a b c →
      deficit a b c≤3*b → Goal a b c) ↔
    SmallDeficitRankTopInputs0225 scopeAfterLowerOddBoundary0225 := by
  constructor
  · intro h a b r ha hb hr hE hBudget hne hp hCap
    have hwindow := (small_deficit_rank_window0225
      (Q:=p26Guard0225) (c:=smallRankHigh0225 a b r) ha hb hr hE).mpr
        ⟨hBudget,hne,le_rfl,hp,hCap⟩
    obtain ⟨hs,hEq,hdef,hq⟩ := hwindow
    have hg : GridSpan a b (smallRankHigh0225 a b r)
        (expected a b (smallRankHigh0225 a b r)) := h hs hq hdef
    simpa only [hEq] using hg
  · intro h a b c hs hq hdef
    let r := expected a b c
    have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
    obtain ⟨hBudget,hl,hu,_⟩ :=
      (small_deficit_rank_window0225 (Q:=p26Guard0225) hs.first hs.ordered₁ hRange.1 hRange.2).mp
        ⟨hs,(rfl : expected a b c=r),hdef,hq⟩
    apply grid_from_rank_top_under_cuts0225 rank_step_recovery_p26_0225 hs hRange.1 hRange.2 (rfl : expected a b c=r)
    exact h a b r hs.first hs.ordered₁ hRange.1 hRange.2 hBudget (hl.trans hu)

#print axioms rank_step_recovery_p26_0225
#print axioms small_deficit_p26_iff_rank_top0225
end RectangularH3.Backwards107

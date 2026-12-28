import TheOrdinaryAndNeighboringTwoOwnerPhysicalTestsShareOneExplicitNativeMassBoundEverywhereDec27
import ActualScalar661HighSmallBoxThirdNineSharp51AndLiveFA22ExactSplitDec26
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd.ExactAllJ81DegreeFailureDec28
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
abbrev NativeTuple := ℕ × ℕ × ℕ × ℕ
private def positiveAndViolated (z : NativeTuple) : Bool :=
  let a := z.1
  let b := z.2.1
  let c := z.2.2.1
  let r := z.2.2.2
  decide (expected a b c = r ∧ 0 < b ∧ 0 < L a b ∧
    ((b-1)/(deficit a b c / b+1)+1) * L a b < deficit a b c)
private theorem actual_all_mass_too_high : J81OriginalRankRosterDec25.all positiveAndViolated = true := by decide +kernel
private theorem data {a b c r : ℕ} (mem : (a,b,c,r) ∈ J81OriginalRankRosterDec25) :
    expected a b c = r ∧ 0 < b ∧ 0 < L a b ∧
    ((b-1)/(deficit a b c / b+1)+1) * L a b < deficit a b c := by
  simpa [positiveAndViolated] using List.all_eq_true.mp actual_all_mass_too_high _ mem
/-- Exact all j exclusion on the original V24 ledger (not a whole-FA nonhit or a grid). -/
theorem no_physical_unrounded_quota_with_required_mass_on_the_whole_original_roster
    {a b c r j : ℕ} (z : (a,b,c,r) ∈ J81OriginalRankRosterDec25)
    (hj : j+1<a) (feas : Bank29.Feasible a b (a*b-r) j) :
    ¬ (a*b-r ≤ (j+1)*(L a b - (j+1)+1)) := by
  obtain ⟨hr,hb,hl,hbad⟩ := data z
  intro mass
  have cap := UniformTrueBudgetExclusionDec27.bounded_native_area hl hb hj feas mass
  exact (not_le_of_gt hbad) (by simpa [deficit,hr] using cap)
/-- The actual two consumers already excluded by the current finite input are false at every original J endpoint. -/
theorem original_ordinary_and_dual_true_native_quota_banks_miss_every_original_J81_quad
    {a b c r : ℕ} (z : (a,b,c,r) ∈ J81OriginalRankRosterDec25) :
    ¬trueOriginalQuotaAndPositiveBank89Dec27 a b c ∧ ¬Bank29.actualDualBankScopeDec27 a b c := by
  obtain ⟨_,hb,hl,hbad⟩ := data z
  exact UniformTrueBudgetExclusionDec27.both_actual_original_quota_tests_fail_after_same_universal_native_mass_bound hb hl hbad
end RectangularH3.Backwards107.YearEnd.ExactAllJ81DegreeFailureDec28

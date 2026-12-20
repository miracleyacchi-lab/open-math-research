import OfficialAfterArchiveBinary
import EarlyThirdAnalyticGrid100

namespace RectangularH3.Backwards107
open scoped Nat

def thirdWideNonFourHitNext : Scope := fun a b c =>
  c = a+b+1 ∧ 25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b ∧
  expected a b c ≠ (a*(2*b+3)) ⌈/⌉ 4

theorem thirdWideNonFourHit_valid : Valid thirdWideNonFourHitNext := by
  rintro a b c _ ⟨rfl,ha,hb,hb',hne⟩
  exact EarlyTransport46.third_gap_analytic_pure_grid100 ha hb hb' hne

theorem official_after_archive_binary_and_third_wide_non_four_ends :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) :=
  official_after_g9_and_archive_binary_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdWideNonFourHit_valid)).trans all_iff_ends)

#print axioms thirdWideNonFourHit_valid
#print axioms official_after_archive_binary_and_third_wide_non_four_ends
end RectangularH3.Backwards107

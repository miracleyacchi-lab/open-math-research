import OfficialAfterArchiveBinary
import EarlyThirdAnalyticGrid100
import ThirdFourGrid103
import Lean.Elab.Tactic.Omega

namespace RectangularH3.Backwards107
open scoped Nat

def thirdWideOrFourHitNext : Scope := fun a b c =>
  c = a+b+1 ∧
    ((25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b) ∨
    (6 ≤ a ∧ 17 ≤ b ∧ expected a b c = (a*(2*b+3)) ⌈/⌉ 4))

theorem thirdWideOrFourHit_valid : Valid thirdWideOrFourHitNext := by
  rintro a b c _ ⟨rfl, h⟩
  rcases h with ⟨ha,hb,hb'⟩ | ⟨ha,hb,hF⟩
  · by_cases hF : expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4
    · exact EarlyTransport46.third_gap_direct_four_grid103 (by omega) (by omega) hF
    · exact EarlyTransport46.third_gap_analytic_pure_grid100 ha hb hb' hF
  · exact EarlyTransport46.third_gap_direct_four_grid103 ha hb hF

theorem official_after_archive_binary_and_third_analytic_ends :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideOrFourHitNext) :=
  official_after_g9_and_archive_binary_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdWideOrFourHit_valid)).trans all_iff_ends)

#print axioms thirdWideOrFourHit_valid
#print axioms official_after_archive_binary_and_third_analytic_ends
end RectangularH3.Backwards107

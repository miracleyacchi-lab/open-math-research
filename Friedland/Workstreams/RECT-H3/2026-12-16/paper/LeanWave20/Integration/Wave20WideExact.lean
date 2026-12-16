import Wave20WideResidual
import Wave20Small

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18

theorem official_target_iff_wide20 :
    H3Exact ↔ (SmallRemaining20 ∧ ShortPencil.Wide.NarrowRemaining 12 ∧ NearAfterPencil20 ∧ LongAfterPencil20) :=
  official_target_iff_pencil20 small_exact_twenty

#print axioms official_target_iff_wide20
end RectangularH3.SubmissionWave20

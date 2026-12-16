import Wave20WideResidual
import PencilWideSmall

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
open ShortPencil

theorem official_target_iff_all_filters20 :
    H3Exact ↔ (Wide.SmallRemaining ∧ Wide.NarrowRemaining 12 ∧ NearAfterPencil20 ∧ LongAfterPencil20) :=
  official_target_iff_pencil20 (small_exact_twenty.trans Wide.small_iff)

#print axioms official_target_iff_all_filters20
end RectangularH3.SubmissionWave20

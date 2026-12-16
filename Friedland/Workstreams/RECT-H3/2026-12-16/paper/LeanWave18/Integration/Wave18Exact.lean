import Wave18Reduce
import Wave18Short

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16

theorem official_target_iff_remaining :
    H3Exact ↔ (SmallShortRemaining ∧ SubmissionWave10.ShortSeedsAbove 12 ∧ NearOpen ∧ LongOpen) :=
  exact_reduce_with_short short_remaining_exact

#print axioms official_target_iff_remaining
end RectangularH3.SubmissionWave18

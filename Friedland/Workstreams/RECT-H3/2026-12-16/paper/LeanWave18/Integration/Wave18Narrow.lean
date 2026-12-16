import Wave18Reduce
import Wave18OneShort
import ShortFirstMargin

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

theorem official_target_iff_narrow :
    H3Exact ↔ (SmallOneEight ∧ ShortPerfect.NarrowAbove 12 ∧ NearOpen ∧ LongOpen) := by
  rw [exact_reduce_with_short short_one_eight_exact, ShortPerfect.narrow_iff 12]

#print axioms official_target_iff_narrow
end RectangularH3.SubmissionWave18

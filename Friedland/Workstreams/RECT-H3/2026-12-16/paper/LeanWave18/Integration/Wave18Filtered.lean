import Wave18Reduce
import Wave18OneShort
import ShortSeedElimination

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

theorem official_target_iff_filtered :
    H3Exact ↔ (SmallOneEight ∧ ShortPerfect.FilteredAbove 12 ∧ NearOpen ∧ LongOpen) := by
  rw [exact_reduce_with_short short_one_eight_exact, ShortPerfect.reduced_above 12]

#print axioms official_target_iff_filtered
end RectangularH3.SubmissionWave18

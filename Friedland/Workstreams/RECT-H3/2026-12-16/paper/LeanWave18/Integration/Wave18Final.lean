import Wave18Reduce
import Wave18TenShort
import ShortFirstMargin

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

theorem official_target_iff_wave18 :
    H3Exact ↔ (SmallTenRemaining ∧ ShortPerfect.NarrowAbove 12 ∧ NearOpen ∧ LongOpen) := by
  rw [exact_reduce_with_short short_ten_exact, ShortPerfect.narrow_iff 12]

#print axioms official_target_iff_wave18
end RectangularH3.SubmissionWave18

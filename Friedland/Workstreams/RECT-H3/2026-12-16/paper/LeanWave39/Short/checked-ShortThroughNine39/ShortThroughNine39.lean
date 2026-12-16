import AllSmallSeven24
import Wave20EightShort
import NineShortTerminal27

/-! All small short widths prior to the two unresolved twelve-row
points. These are applications of the actual families, not a use of
a global conjunction to infer that isolated coordinates hold. -/
namespace RectangularH3.SubmissionWave39

theorem short_through_nine {a b c : ℕ} (hs : Strict a b c)
    (ha : a ≤ 9) (hc : c ≤ L a b) :
    GridSpan a b c (expected a b c) := by
  by_cases h : a ≤ 7
  · exact SubmissionWave24.all_short_four_to_seven hs h hc
  have h' : a = 8 ∨ a = 9 := by omega
  rcases h' with rfl | rfl
  · exact SubmissionWave16.short_eight hs hc
  · exact SubmissionWave26.nine_all_short26 hs hc

#print axioms short_through_nine
end RectangularH3.SubmissionWave39

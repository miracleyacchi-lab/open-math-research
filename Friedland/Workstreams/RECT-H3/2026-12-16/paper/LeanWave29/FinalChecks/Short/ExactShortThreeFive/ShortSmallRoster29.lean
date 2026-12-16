import ShortSmallRoster28
import ShortA10Drop71W28
import ShortA12Drop49W28

namespace RectangularH3.SubmissionWave29
open SubmissionWave21 SubmissionWave27 SubmissionWave28

/-- The exact small short-axis component of the official residual system.
The lists are literal (b,c-b) pairs. No residual list equivalence is used
as a substitute for a proof of any of the eight listed witnesses. -/
theorem small_refined_iff_eight29 :
    SmallRefined21 ↔ ShortTenTwelve27
      [(92,5), (133,3), (154,1)]
      [(62,3), (69,1), (89,6), (120,4), (139,2)] := by
  rw [← ten_after_71_exact28, ← twelve_after_49_exact28]
  exact small_refined_iff_current_rosters28.trans (and_congr
    (ten_after_14_iff27.symm.trans ten_after_71_iff28)
    (twelve_roster_iff27.symm.trans twelve_after_49_iff28))

#print axioms small_refined_iff_eight29
end RectangularH3.SubmissionWave29

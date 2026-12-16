import Wave12Exact
import ShortSevenCertificate
import Wave14KnownShort
import KnownFiniteWave7
import KnownAddedWave8
import KnownOddWave8
import KnownUniformWave8
import Wave9Divisible
import Wave9Nine
import Wave9Four
import SecondCompleted
import MatchingCovers

namespace RectangularH3.SubmissionWave14
open Boundary.Matching

theorem verified_history : H3Exact ↔ SubmissionWave12.LaterRemaining :=
  SubmissionWave12.exact_iff_later
  SubmissionWave7.finite_verified knownShort
  SubmissionWave8.added_verified SubmissionWave8.odd_verified SubmissionWave8.uniform_verified
  SubmissionWave9.divisibleCertificate SubmissionWave9.nineCertificate SubmissionWave9.fourCertificate
  (fun _ _ _ ha hs hc => G59.short_grid_first_le_six hs (by omega) hc)
  (fun _ _ _ hs hd => Four.strict_second hs hd)
  (fun _ _ _ hs hm => grid_of_cover hs hm)
  SubmissionWave12.shortSevenCertificate

#print axioms verified_history
end RectangularH3.SubmissionWave14

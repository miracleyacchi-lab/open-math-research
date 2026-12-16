import ShortSevenCases
import ShortSevenOutside

namespace RectangularH3.SubmissionWave12

theorem shortSevenCertificate : ShortSevenCertificate :=
  fun _ _ _ hs h => G59.short_first_le_seven_off_two_tails hs h.1 h.2.1 h.2.2

#print axioms shortSevenCertificate
end RectangularH3.SubmissionWave12

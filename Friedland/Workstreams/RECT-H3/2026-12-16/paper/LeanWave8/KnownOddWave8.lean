import Wave8Cases
import OddSecondChecked
namespace RectangularH3.SubmissionWave8
theorem odd_verified : OddCertificate := by
  intro a b c hs h
  exact Four.odd_second_checked hs h.1 h.2.1 h.2.2
#print axioms odd_verified
end RectangularH3.SubmissionWave8

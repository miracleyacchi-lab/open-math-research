import FourOddThree
import Wave9Cases

namespace RectangularH3.SubmissionWave9
theorem fourCertificate : Cert FourSecondCovered := by
  intro a b c hs hp
  rcases hp with ⟨rfl,hE,hn⟩
  exact Four.four_second_except_pressure hs hE hn

#print axioms fourCertificate
end RectangularH3.SubmissionWave9

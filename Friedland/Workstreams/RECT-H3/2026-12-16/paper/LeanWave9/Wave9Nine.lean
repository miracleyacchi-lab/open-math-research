import B9SquareFull
import Wave9Cases

namespace RectangularH3.SubmissionWave9
theorem nineCertificate : Cert (fun a b _ => SquareNine a b) := by
  intro a b c hs hp
  rcases hp with ⟨rfl,rfl⟩
  exact grid_square_nine_last hs

#print axioms nineCertificate
end RectangularH3.SubmissionWave9

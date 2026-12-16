import SubmissionWave8
import Wave9Cases

namespace RectangularH3.SubmissionWave9

structure Residual (a b c : ℕ) : Prop extends toPrevious9 : SubmissionWave8.Residual a b c where
  notDivisibleLong : ¬ DivisibleLong a b c
  notSquareNine : ¬ SquareNine a b
  notFourSecondCovered : ¬ FourSecondCovered a b c

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_remaining (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : Cert DivisibleLong) (h9 : Cert (fun a b _ => SquareNine a b)) (h4 : Cert FourSecondCovered) :
    H3Exact ↔ Remaining := by
  constructor
  · exact fun h a b c hs _ => exact_iff_grid.mp h a b c hs
  · intro h
    apply (SubmissionWave8.exact_iff_remaining hF hS hA hO hU).mpr
    intro a b c hs hp
    by_cases hl : DivisibleLong a b c
    · exact hL a b c hs hl
    by_cases hq : SquareNine a b
    · exact h9 a b c hs hq
    by_cases hz : FourSecondCovered a b c
    · exact h4 a b c hs hz
    exact h a b c hs ⟨hp,hl,hq,hz⟩

#print axioms exact_iff_remaining
end RectangularH3.SubmissionWave9

import Wave11Focus
import MatchingCases

namespace RectangularH3.SubmissionWave12
open Boundary.Matching

abbrev MatchCertificate : Prop :=
  ∀ a b c, Strict a b c → Covers a b c → GridSpan a b c (expected a b c)

structure Residual (a b c : ℕ) : Prop extends toPrevious12 : SubmissionWave11.Residual a b c where
  matching : ¬Covers a b c

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_remaining (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : SubmissionWave9.Cert SubmissionWave9.DivisibleLong)
    (h9 : SubmissionWave9.Cert (fun a b _ => SubmissionWave9.SquareNine a b))
    (h4 : SubmissionWave9.Cert SubmissionWave9.FourSecondCovered)
    (hLow : SubmissionWave11.ShortLow) (hSecond : SubmissionWave11.SecondLayer)
    (hM : MatchCertificate) : H3Exact ↔ Remaining := by
  constructor
  · intro H a b c hs _
    exact exact_iff_grid.mp H a b c hs
  · intro H
    apply (SubmissionWave11.exact_iff_remaining hF hS hA hO hU hL h9 h4 hLow hSecond).mpr
    intro a b c hs hp
    by_cases h : Covers a b c
    · exact hM a b c hs h
    · exact H a b c hs ⟨hp,h⟩

#print axioms exact_iff_remaining
end RectangularH3.SubmissionWave12

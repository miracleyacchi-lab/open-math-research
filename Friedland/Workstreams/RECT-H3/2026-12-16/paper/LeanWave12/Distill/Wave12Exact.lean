import Wave12Reduce
import ShortSevenCases

namespace RectangularH3.SubmissionWave12

structure LaterResidual (a b c : ℕ) : Prop extends beforeShort : Residual a b c where
  short7 : ¬ ClosedShortSeven a b c

abbrev LaterRemaining : Prop :=
  ∀ a b c, Strict a b c → LaterResidual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_later (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : SubmissionWave9.Cert SubmissionWave9.DivisibleLong)
    (h9 : SubmissionWave9.Cert (fun a b _ => SubmissionWave9.SquareNine a b))
    (h4 : SubmissionWave9.Cert SubmissionWave9.FourSecondCovered)
    (hLow : SubmissionWave11.ShortLow) (hSecond : SubmissionWave11.SecondLayer)
    (hM : MatchCertificate) (h7 : ShortSevenCertificate) :
    H3Exact ↔ LaterRemaining := by
  constructor
  · intro H a b c hs _
    exact exact_iff_grid.mp H a b c hs
  · intro H
    apply (exact_iff_remaining hF hS hA hO hU hL h9 h4 hLow hSecond hM).mpr
    intro a b c hs hr
    by_cases hc : ClosedShortSeven a b c
    · exact h7 a b c hs hc
    · exact H a b c hs ⟨hr,hc⟩

#print axioms exact_iff_later
end RectangularH3.SubmissionWave12

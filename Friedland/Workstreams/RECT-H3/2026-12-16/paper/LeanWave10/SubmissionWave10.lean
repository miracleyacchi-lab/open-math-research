import SubmissionWave9
import Wave10Routes

namespace RectangularH3.SubmissionWave10

structure RequiredRoutes : Prop where
  short : ShortSeeds
  nearAbove : ∀ a b c, Strict a b c → SubmissionWave9.Residual a b c →
    L a b<c → c≤L a b+4 → GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → SubmissionWave9.Residual a b c →
    L a b+5≤c → GridSpan a b c (expected a b c)

/-- Exact sufficient inputs after Wave 9 and the short-axis induction.
The short seed condition is necessary only on the formalized route;
no claim is made that any other listed arithmetic gate is necessary. -/
theorem exact_of_routes (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : SubmissionWave9.Cert SubmissionWave9.DivisibleLong)
    (h9 : SubmissionWave9.Cert (fun a b _ => SubmissionWave9.SquareNine a b))
    (h4 : SubmissionWave9.Cert SubmissionWave9.FourSecondCovered)
    (hs : ShortFromSeeds) (hc : RequiredRoutes) : H3Exact := by
  apply (SubmissionWave9.exact_iff_remaining hF hS hA hO hU hL h9 h4).mpr
  intro a b c h hR
  by_cases hh : c≤L a b
  · exact hs hc.short a b c h hh
  · by_cases hi : c≤L a b+4
    · exact hc.nearAbove a b c h hR (by omega) hi
    · exact hc.long a b c h hR (by omega)

#print axioms exact_of_routes
end RectangularH3.SubmissionWave10

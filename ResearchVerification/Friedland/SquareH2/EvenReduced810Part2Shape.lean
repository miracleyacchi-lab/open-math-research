import ResearchVerification.Friedland.SquareH2.EvenReduced810Part2Data

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810
open EvenLiteralCertificate SquareWidthAnchors
open EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : normalized layout d2 2 31 10 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : covers (r:=31) (m:=10) layout d2 2 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenReduced810

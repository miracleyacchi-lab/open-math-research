import ResearchVerification.Friedland.SquareH2.EvenReduced810Part1Data

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810
open EvenLiteralCertificate SquareWidthAnchors
open EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : normalized layout d1 1 31 10 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : covers (r:=31) (m:=10) layout d1 1 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized1
#print axioms covers1
end ResearchVerification.Friedland.SquareH2.EvenReduced810

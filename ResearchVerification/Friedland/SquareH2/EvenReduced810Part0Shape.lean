import ResearchVerification.Friedland.SquareH2.EvenReduced810Part0Data

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810
open EvenLiteralCertificate SquareWidthAnchors
open EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : normalized layout d0 0 31 10 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : covers (r:=31) (m:=10) layout d0 0 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenReduced810

import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Data

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810
open EvenLiteralCertificate SquareWidthAnchors
open EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : normalized layout d3 3 31 10 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : covers (r:=31) (m:=10) layout d3 3 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized3
#print axioms covers3
end ResearchVerification.Friedland.SquareH2.EvenReduced810

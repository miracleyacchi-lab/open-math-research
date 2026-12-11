import ResearchVerification.Friedland.SquareH2.EvenSeeded14_22Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_22

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 121 22 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=121) (m:=22)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_22

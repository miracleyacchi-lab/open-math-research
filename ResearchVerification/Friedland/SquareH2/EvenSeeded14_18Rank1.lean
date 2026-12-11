import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_18

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenReducedCertificate.verified
    (layout plan) (data 1) 1 95 18 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked1
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_18

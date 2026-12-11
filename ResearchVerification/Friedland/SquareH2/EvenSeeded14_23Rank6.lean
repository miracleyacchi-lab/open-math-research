import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : EvenReducedCertificate.verified
    (layout plan) (data 6) 6 128 23 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked6
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) (data 0) 0 36 10 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10

import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_14

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenReducedCertificate.verified
    (layout plan) (data 5) 5 62 14 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_14

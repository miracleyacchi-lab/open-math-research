import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_12

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 51 12 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked2
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_12

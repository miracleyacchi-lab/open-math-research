import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenReducedCertificate.verified
    (layout plan) (data 3) 3 115 21 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked3
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

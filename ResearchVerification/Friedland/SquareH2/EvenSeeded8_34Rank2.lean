import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_34

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenReducedCertificate.verified
    (layout plan) (data 2) 2 125 34 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked2
end ResearchVerification.Friedland.SquareH2.EvenSeeded8_34

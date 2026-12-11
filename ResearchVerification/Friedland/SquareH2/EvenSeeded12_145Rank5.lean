import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenReducedCertificate.verified
    (layout plan) (data 5) 5 841 145 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

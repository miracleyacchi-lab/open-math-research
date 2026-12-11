import ResearchVerification.Friedland.SquareH2.EvenSeeded12_17Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_17

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 79 17 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=79) (m:=17)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized4
#print axioms covers4
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_17

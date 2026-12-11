import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_36

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 162 36 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=162) (m:=36)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized3
#print axioms covers3
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_36

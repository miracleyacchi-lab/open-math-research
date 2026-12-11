import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : EvenReducedCertificate.normalized
    (layout plan) (data 1) 1 128 23 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : EvenReducedCertificate.covers (r:=128) (m:=23)
    (layout plan) (data 1) 1 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized1
#print axioms covers1
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

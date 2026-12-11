import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized6 : EvenReducedCertificate.normalized
    (layout plan) (data 6) 6 108 20 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers6 : EvenReducedCertificate.covers (r:=108) (m:=20)
    (layout plan) (data 6) 6 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized6
#print axioms covers6
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

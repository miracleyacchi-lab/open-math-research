import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 108 20 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=108) (m:=20)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized4
#print axioms covers4
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

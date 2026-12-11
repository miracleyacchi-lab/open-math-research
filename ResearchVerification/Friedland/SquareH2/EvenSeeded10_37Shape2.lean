import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_37

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 167 37 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=167) (m:=37)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_37

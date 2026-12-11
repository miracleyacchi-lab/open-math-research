import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_12

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 51 12 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=51) (m:=12)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_12

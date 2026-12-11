import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_76

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 361 76 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=361) (m:=76)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_76

import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 64 16 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=64) (m:=16)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16

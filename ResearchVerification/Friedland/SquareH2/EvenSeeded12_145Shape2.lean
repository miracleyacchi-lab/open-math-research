import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 841 145 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=841) (m:=145)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

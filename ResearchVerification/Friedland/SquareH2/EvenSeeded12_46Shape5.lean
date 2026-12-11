import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_46

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized5 : EvenReducedCertificate.normalized
    (layout plan) (data 5) 5 249 46 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers5 : EvenReducedCertificate.covers (r:=249) (m:=46)
    (layout plan) (data 5) 5 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized5
#print axioms covers5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_46

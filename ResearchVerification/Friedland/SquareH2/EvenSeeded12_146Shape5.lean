import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized5 : EvenReducedCertificate.normalized
    (layout plan) (data 5) 5 847 146 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers5 : EvenReducedCertificate.covers (r:=847) (m:=146)
    (layout plan) (data 5) 5 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized5
#print axioms covers5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Input

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_45

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 243 45 (by decide) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=243) (m:=45)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  decide +kernel

#print axioms normalized4
#print axioms covers4
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_45

import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape0

/-! The exact rank check is isolated from the failed pilot's shape checks.
All factors and selected columns are defined in Shape0. -/
namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenReducedCertificate.verified
    (layout plan) reduced0 0 119 20 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked0
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

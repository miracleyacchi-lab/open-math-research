import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked7 : EvenSeededLiteral.verified plan 7 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked7
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

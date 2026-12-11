import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenSeededLiteral.verified plan 0 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked0
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20

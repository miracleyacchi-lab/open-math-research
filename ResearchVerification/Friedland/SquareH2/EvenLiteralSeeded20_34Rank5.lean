import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenSeededLiteral.verified plan 5 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked5
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34

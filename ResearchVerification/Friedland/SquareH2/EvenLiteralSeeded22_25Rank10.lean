import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked10 : EvenSeededLiteral.verified plan 10 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked10
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

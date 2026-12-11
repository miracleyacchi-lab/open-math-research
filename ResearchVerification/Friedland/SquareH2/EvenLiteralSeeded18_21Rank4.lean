import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : EvenSeededLiteral.verified plan 4 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked4
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21

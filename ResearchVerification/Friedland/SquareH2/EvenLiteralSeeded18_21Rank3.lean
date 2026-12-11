import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenSeededLiteral.verified plan 3 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked3
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21

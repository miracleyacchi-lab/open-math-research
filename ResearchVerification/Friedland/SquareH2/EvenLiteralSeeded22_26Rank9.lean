import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked9 : EvenSeededLiteral.verified plan 9 (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked9
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26

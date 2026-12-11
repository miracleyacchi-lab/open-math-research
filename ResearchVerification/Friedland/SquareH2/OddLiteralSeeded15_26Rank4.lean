import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : OddSeededLiteral.verified plan 4 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked4
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26

import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : OddSeededLiteral.verified plan 3 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked3
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

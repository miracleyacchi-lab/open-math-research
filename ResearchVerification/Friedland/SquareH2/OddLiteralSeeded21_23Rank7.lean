import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked7 : OddSeededLiteral.verified plan 7 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked7
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

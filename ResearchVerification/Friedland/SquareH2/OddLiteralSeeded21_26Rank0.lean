import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : OddSeededLiteral.verified plan 0 3 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked0
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26

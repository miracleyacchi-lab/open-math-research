import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : OddSeededLiteral.verified plan 1 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked1
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

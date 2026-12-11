import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked10 : OddSeededLiteral.verified plan 10 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked10
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

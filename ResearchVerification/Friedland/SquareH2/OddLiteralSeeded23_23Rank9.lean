import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked9 : OddSeededLiteral.verified plan 9 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked9
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

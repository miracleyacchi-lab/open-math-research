import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked8 : OddSeededLiteral.verified plan 8 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked8
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23

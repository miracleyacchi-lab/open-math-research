import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18

open EvenSeededReduced SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : OddSeededLiteral.verified plan 2 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

#print axioms checked2
end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18

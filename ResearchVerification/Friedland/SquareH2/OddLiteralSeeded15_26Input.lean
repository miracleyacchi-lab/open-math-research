import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2027620978.
Recorded original factor SHA256: 6a7a73fe2dcac33a6e4ade3d283a43c8e0248912074702ad7ed2bd9d8edc3553.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 15
  m := 26
  r := 156
  ks := #[31,21,20,21,21,21,21]
  outgoing := #[#[2,2,2,2,2],#[],#[4,4,4,2,2],#[3,3,3,3,3],#[2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26

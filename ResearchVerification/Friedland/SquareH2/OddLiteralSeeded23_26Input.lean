import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028421002.
Recorded original factor SHA256: 8e1de63070ad9f696709ab58459ed8ec1e38f3232161aa81290d60fdaa047e90.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 23
  m := 26
  r := 213
  ks := #[27,19,18,19,18,19,18,19,18,19,19]
  outgoing := #[#[4,4,4,2,2],#[2,2,2,2,2,2,2,2],#[4,4,4,3],#[2,2,2,2,2,2,2,2,2],#[4,4,4,2,3],#[3,3,3,2],#[4,4,4,2,2,3],#[3,3,3,2,2],#[4,4,4,4],#[3,3,3,3],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_26

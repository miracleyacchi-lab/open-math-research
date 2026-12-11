import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028220993.
Recorded original factor SHA256: 18d5ed58afe4d29a8cbd8ff845685b04a6a24f73133e098d864b9638a5279916.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 21
  m := 23
  r := 171
  ks := #[24,16,16,17,16,16,17,16,16,17]
  outgoing := #[#[3,3,3],#[3,3,3,3,3],#[4,4,4,3],#[2,2,2,2,2],#[3,3,3,2,2],#[4,4,2,2,3],#[2],#[2,2,2,2,2,2,2],#[3,3,3,3,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

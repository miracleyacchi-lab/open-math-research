import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028420999.
Recorded original factor SHA256: 91308556ab27d1e77b3033cea1a34bd59d71684853a855f89327cd6f0bac3476.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 23
  m := 23
  r := 182
  ks := #[23,16,16,15,16,16,16,16,15,16,17]
  outgoing := #[#[3,3,3,3,3],#[3,3,3,2],#[2,2,2,2,2],#[5,5,2,2],#[4,4,2,2,3],#[3,3,3,3],#[2,2,2,2,2,2,2],#[2,2],#[4,4,4,2],#[3,3,3,3,2,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

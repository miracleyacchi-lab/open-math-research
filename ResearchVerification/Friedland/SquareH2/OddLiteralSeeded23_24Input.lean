import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028421000.
Recorded original factor SHA256: fbb05e59731b7e3569dcdd43430acdae93cf18111c2afad115884e4699e8faae.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 23
  m := 24
  r := 192
  ks := #[25,16,17,17,16,17,17,16,17,17,17]
  outgoing := #[#[2],#[4,4,2,2,3],#[3,3,3,2],#[2,2,2],#[4,4,4,2],#[3,3,3,3],#[2,2,2,2,2],#[4,4,4,3],#[3,3,3,3,2,2],#[2,2,2,2,2,2,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24

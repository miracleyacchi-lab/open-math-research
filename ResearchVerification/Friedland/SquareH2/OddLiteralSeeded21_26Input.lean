import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028220996.
Recorded original factor SHA256: b43f2e13832179a1af18f4724b5df447ce855697e6a13dd70eb71ebf0dcc1754.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 21
  m := 26
  r := 200
  ks := #[28,19,19,19,19,19,19,19,19,20]
  outgoing := #[#[3,3,3,3,2,2],#[3,3,3,3,3],#[3,3,3,3,3,2],#[3,3,3,3,3,2,2],#[3,3,3,3,3,3],#[4,4,4,2],#[4,4,4,2,2],#[4,4,4,3],#[4,4,4,2,3],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26

import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028020987.
Recorded original factor SHA256: 51309494b6122194de7f3b51766f6106ff012e7b3f0fa5229cfffe81dec6b007.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 19
  m := 23
  r := 160
  ks := #[25,16,17,17,17,17,16,17,18]
  outgoing := #[#[2,2,2,2],#[4,4,4,3],#[3,3,3,3,3,2],#[3,3,3,2,2],#[2,2,2,2,2,2],#[2],#[4,4,4],#[3,3,3,3,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23

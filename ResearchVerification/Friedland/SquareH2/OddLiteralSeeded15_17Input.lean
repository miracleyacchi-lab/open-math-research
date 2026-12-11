import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2027620969.
Recorded original factor SHA256: 52895683aa21a51ee54afdf11166efebb11ed9f734a89680568b109ba1c4ff01.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 15
  m := 17
  r := 93
  ks := #[18,12,12,13,12,12,14]
  outgoing := #[#[2,2,2,2,2,2],#[3,3,3,2],#[4,4,2,2],#[2,2],#[2,2,2,2,2,2],#[3,3,3,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17

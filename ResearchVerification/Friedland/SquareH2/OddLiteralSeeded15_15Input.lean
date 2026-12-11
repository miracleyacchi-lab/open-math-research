import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2027620967.
Recorded original factor SHA256: c00efe97a58a89c2af884a5fa177387b6414b382c5efecdc2eafe7981376652a.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 15
  m := 15
  r := 79
  ks := #[15,11,10,10,11,10,12]
  outgoing := #[#[3,3,3],#[2],#[3,3,2],#[4,4,2],#[2,2,2,2,2],#[4,2,2,3],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

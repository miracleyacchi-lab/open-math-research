import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2027820976.
Recorded original factor SHA256: 25035fc1ee3ae2a998f45b7d3e63a76fa3f85609958f6407528661239fdb78d9.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 17
  m := 18
  r := 108
  ks := #[19,12,13,13,12,13,13,13]
  outgoing := #[#[2],#[4,4,2],#[3,3,2,2],#[2,2,2],#[4,4,3],#[3,3,3,2],#[2,2,2,2,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18

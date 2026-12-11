import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2027820993.
Recorded original factor SHA256: c4c969f772b29c17b800fd99f7edf84a16cb733f9d35682adc7b0b48cbb9aa3e.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_35

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 17
  m := 35
  r := 245
  ks := #[43,29,28,29,29,29,29,29]
  outgoing := #[#[2,2,2,2,2,2,2,2],#[2,2],#[4,4,4,4,4],#[3,3,3,3,3,3,3,3],#[3,3,3,3,3,3],#[2,2,2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2,2],#[]]
  swaps := #[] }

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_35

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : OddSeededLiteral.verified plan 0 3 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : OddSeededLiteral.verified plan 1 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : OddSeededLiteral.verified plan 2 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : OddSeededLiteral.verified plan 3 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : OddSeededLiteral.verified plan 4 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : OddSeededLiteral.verified plan 5 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : OddSeededLiteral.verified plan 6 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked7 : OddSeededLiteral.verified plan 7 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

theorem square : BoundedSquare 17 35 := by
  apply OddSeededLiteral.bounded_of_plan 8 plan (by decide) (by decide) (by decide)
    (by decide) checked0
  intro i hi
  fin_cases i
  · omega
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_35

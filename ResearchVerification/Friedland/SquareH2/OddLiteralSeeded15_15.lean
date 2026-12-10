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

theorem square : BoundedSquare 15 15 := by
  apply OddSeededLiteral.bounded_of_plan 7 plan (by decide) (by decide) (by decide)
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

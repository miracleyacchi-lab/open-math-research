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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked8 : OddSeededLiteral.verified plan 8 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked9 : OddSeededLiteral.verified plan 9 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked10 : OddSeededLiteral.verified plan 10 2 (by decide) (by decide) (by decide)=true := by
  decide +kernel

theorem square : BoundedSquare 23 23 := by
  apply OddSeededLiteral.bounded_of_plan 11 plan (by decide) (by decide) (by decide)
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
  · exact checked8
  · exact checked9
  · exact checked10

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

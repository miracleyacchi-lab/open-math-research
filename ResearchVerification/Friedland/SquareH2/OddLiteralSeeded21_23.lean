import ResearchVerification.Friedland.SquareH2.OddSeededLiteral

/-! Retained exact original fixed seed 2028220993.
Recorded original factor SHA256: 18d5ed58afe4d29a8cbd8ff845685b04a6a24f73133e098d864b9638a5279916.
This is a proof script candidate, not a checked Lean theorem yet. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 21
  m := 23
  r := 171
  ks := #[24,16,16,17,16,16,17,16,16,17]
  outgoing := #[#[3,3,3],#[3,3,3,3,3],#[4,4,4,3],#[2,2,2,2,2],#[3,3,3,2,2],#[4,4,2,2,3],#[2],#[2,2,2,2,2,2,2],#[3,3,3,3,2],#[]]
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

theorem square : BoundedSquare 21 23 := by
  apply OddSeededLiteral.bounded_of_plan 10 plan (by decide) (by decide) (by decide)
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23

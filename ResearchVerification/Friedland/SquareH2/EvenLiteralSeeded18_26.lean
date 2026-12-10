import ResearchVerification.Friedland.SquareH2.EvenSeededLiteral

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 18
  m := 26
  r := 179
  ks := #[19,20,20,20,20,20,20,20,20]
  outgoing := #[#[4,4,4,3,2],#[3,3,3,3,3,3,2],#[3,3,3,3,3,2],#[3,3,3,3,2],#[2,2,2,2,2,2,2,2,2,2],#[2,2,2,2,2,2,2],#[2,2,2,2],#[2],#[]]
  swaps := #[] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : EvenSeededLiteral.verified plan 0 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : EvenSeededLiteral.verified plan 1 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : EvenSeededLiteral.verified plan 2 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : EvenSeededLiteral.verified plan 3 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : EvenSeededLiteral.verified plan 4 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : EvenSeededLiteral.verified plan 5 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : EvenSeededLiteral.verified plan 6 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked7 : EvenSeededLiteral.verified plan 7 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked8 : EvenSeededLiteral.verified plan 8 (by decide) (by decide)=true := by
  decide +kernel

theorem square_26 : BoundedSquare 18 26 := by
  apply EvenSeededLiteral.bounded_of_plan 9 plan (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8

#print axioms square_26

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26

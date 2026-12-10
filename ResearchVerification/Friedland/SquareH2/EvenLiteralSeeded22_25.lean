import ResearchVerification.Friedland.SquareH2.EvenSeededLiteral

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 22
  m := 25
  r := 197
  ks := #[17,18,18,18,18,18,17,18,18,18,19]
  outgoing := #[#[4,4,4,2,2],#[3,3,3,3,3,2],#[3,3,3,3],#[2,2,2,2,2,2,2,2],#[2,2,2,2],#[],#[4,4,4,2,2],#[3,3,3,3,3,2],#[3,3,3,3],#[2,2,2,2,2,2,2,2],#[]]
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked9 : EvenSeededLiteral.verified plan 9 (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked10 : EvenSeededLiteral.verified plan 10 (by decide) (by decide)=true := by
  decide +kernel

theorem square_25 : BoundedSquare 22 25 := by
  apply EvenSeededLiteral.bounded_of_plan 11 plan (by decide) (by decide) (by decide)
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
  · exact checked9
  · exact checked10

#print axioms square_25

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

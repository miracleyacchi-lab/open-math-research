import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w121 : Array (Array ℕ) := #[#[115,0,0,0,0,0,1,3,4],
  #[80,1,11,0,0,0,3,3,4],
  #[45,2,22,0,0,0,3,3,4],
  #[14,0,34,0,0,0,3,3,4],
  #[98,1,5,0,0,0,3,3,4],
  #[63,2,16,0,0,0,3,3,4],
  #[32,0,28,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_121 : BoundedSquare 14 121 := by
  apply bounded_of_rows 7 121 w121
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w246 : Array (Array ℕ) := #[#[240,0,0,0,0,0,1,3,4],
  #[203,2,11,0,0,0,3,3,4],
  #[169,1,23,0,0,0,3,3,4],
  #[135,0,35,0,0,0,3,3,4],
  #[98,2,46,0,0,0,3,3,4],
  #[64,1,58,0,0,0,3,3,4],
  #[31,0,70,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_246 : BoundedSquare 14 246 := by
  apply bounded_of_rows 7 246 w246
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w247 : Array (Array ℕ) := #[#[241,0,0,0,0,0,1,3,4],
  #[204,2,11,0,0,0,3,3,4],
  #[170,1,23,0,0,0,3,3,4],
  #[136,0,35,0,0,0,3,3,4],
  #[99,2,46,0,0,0,3,3,4],
  #[65,1,58,0,0,0,3,3,4],
  #[32,0,70,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_247 : BoundedSquare 14 247 := by
  apply bounded_of_rows 7 247 w247
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule10

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w11 : Array (Array ℕ) := #[#[8,0,0,0,0,0,1,1,1],\n  #[8,0,0,0,0,0,1,1,1],\n  #[8,0,0,0,0,0,1,1,1],\n  #[8,0,0,0,0,0,1,1,1],\n  #[9,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_11 : BoundedSquare 10 11 := by
  apply bounded_of_rows 5 11 w11
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w12 : Array (Array ℕ) := #[#[9,0,0,0,0,0,1,1,1],\n  #[9,0,0,0,0,0,1,1,1],\n  #[9,0,0,0,0,0,1,1,1],\n  #[9,0,0,0,0,0,1,1,1],\n  #[9,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_12 : BoundedSquare 10 12 := by
  apply bounded_of_rows 5 12 w12
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w13 : Array (Array ℕ) := #[#[10,0,0,0,0,0,1,1,1],\n  #[10,0,0,0,0,0,1,1,1],\n  #[10,0,0,0,0,0,1,1,1],\n  #[10,0,0,0,0,0,1,1,1],\n  #[10,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_13 : BoundedSquare 10 13 := by
  apply bounded_of_rows 5 13 w13
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_11

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule10

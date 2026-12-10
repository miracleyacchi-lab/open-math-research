import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule12

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w13 : Array (Array ℕ) := #[#[9,0,0,0,0,0,1,2,2],\n  #[2,4,0,0,0,0,2,1,1],\n  #[9,0,0,0,0,0,1,2,2],\n  #[2,4,0,0,0,0,2,1,1],\n  #[9,0,0,0,0,0,1,2,2],\n  #[2,4,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_13 : BoundedSquare 12 13 := by
  apply bounded_of_rows 6 13 w13
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w15 : Array (Array ℕ) := #[#[11,0,0,0,0,0,1,2,2],\n  #[5,3,0,0,0,0,2,2,2],\n  #[0,6,0,0,0,0,2,1,1],\n  #[11,0,0,0,0,0,1,2,2],\n  #[5,3,0,0,0,0,2,2,2],\n  #[0,6,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_15 : BoundedSquare 12 15 := by
  apply bounded_of_rows 6 15 w15
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w18 : Array (Array ℕ) := #[#[14,0,0,0,0,0,1,2,2],\n  #[12,1,0,0,0,0,2,2,2],\n  #[10,2,0,0,0,0,2,2,2],\n  #[8,3,0,0,0,0,2,2,2],\n  #[6,4,0,0,0,0,2,2,2],\n  #[5,5,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_18 : BoundedSquare 12 18 := by
  apply bounded_of_rows 6 18 w18
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w20 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_20 : BoundedSquare 12 20 := by
  apply bounded_of_rows 6 20 w20
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w21 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_21 : BoundedSquare 12 21 := by
  apply bounded_of_rows 6 21 w21
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_13

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule12

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w29 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,3,4],
  #[1,2,6,0,0,0,3,3,4],
  #[11,0,4,0,0,0,3,2,2],
  #[14,4,0,0,0,0,2,3,4],
  #[0,0,8,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,3,4],
  #[1,2,6,0,0,0,3,3,4],
  #[11,0,4,0,0,0,3,2,2],
  #[15,4,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 18 29 := by
  apply bounded_of_rows 9 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[9,8,0,0,0,0,2,1,1],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[9,8,0,0,0,0,2,1,1],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[9,8,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 18 31 := by
  apply bounded_of_rows 9 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,4],
  #[8,0,6,0,0,0,3,2,2],
  #[15,5,0,0,0,0,2,3,4],
  #[1,2,7,0,0,0,3,2,2],
  #[6,10,0,0,0,0,2,1,1],
  #[25,0,0,0,0,0,1,3,4],
  #[8,0,6,0,0,0,3,2,2],
  #[15,5,0,0,0,0,2,3,4],
  #[2,2,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 18 32 := by
  apply bounded_of_rows 9 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,3,4],
  #[9,2,5,0,0,0,3,2,2],
  #[25,1,0,0,0,0,2,3,4],
  #[10,0,6,0,0,0,3,2,2],
  #[23,2,0,0,0,0,2,3,4],
  #[8,1,6,0,0,0,3,3,4],
  #[24,0,1,0,0,0,3,3,4],
  #[6,2,6,0,0,0,3,3,4],
  #[23,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 18 34 := by
  apply bounded_of_rows 9 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

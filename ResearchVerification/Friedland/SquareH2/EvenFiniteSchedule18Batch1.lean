import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w23 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,2,2],
  #[15,1,0,0,0,0,2,2,2],
  #[13,2,0,0,0,0,2,3,4],
  #[14,0,1,0,0,0,3,3,4],
  #[12,1,1,0,0,0,3,3,4],
  #[10,2,1,0,0,0,3,3,4],
  #[11,0,2,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,3,4],
  #[8,2,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 18 23 := by
  apply bounded_of_rows 9 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 18 24 := by
  apply bounded_of_rows 9 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 18 25 := by
  apply bounded_of_rows 9 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,4],
  #[0,0,7,0,0,0,3,3,4],
  #[4,1,5,0,0,0,3,3,4],
  #[8,2,3,0,0,0,3,2,2],
  #[9,6,0,0,0,0,2,2,2],
  #[19,1,0,0,0,0,2,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[0,0,7,0,0,0,3,3,4],
  #[5,1,5,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 18 27 := by
  apply bounded_of_rows 9 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w22 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,2,2],
  #[11,2,0,0,0,0,2,2,2],
  #[7,4,0,0,0,0,2,2,2],
  #[3,6,0,0,0,0,2,2,2],
  #[0,8,0,0,0,0,2,1,1],
  #[15,0,0,0,0,0,1,2,2],
  #[11,2,0,0,0,0,2,2,2],
  #[7,4,0,0,0,0,2,2,2],
  #[3,6,0,0,0,0,2,3,4],
  #[5,2,2,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 22 22 := by
  apply bounded_of_rows 11 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w23 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 22 23 := by
  apply bounded_of_rows 11 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 22 24 := by
  apply bounded_of_rows 11 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[2,0,6,0,0,0,3,2,2],
  #[0,10,0,0,0,0,2,2,2],
  #[15,2,0,0,0,0,2,4,6],
  #[5,0,1,3,0,0,4,3,4],
  #[6,1,4,0,0,0,3,2,2],
  #[10,5,0,0,0,0,2,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[2,0,6,0,0,0,3,2,2],
  #[0,10,0,0,0,0,2,2,2],
  #[16,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 22 27 := by
  apply bounded_of_rows 11 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

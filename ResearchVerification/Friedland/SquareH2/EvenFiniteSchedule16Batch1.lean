import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w21 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,3,4],
  #[1,0,5,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,3,4],
  #[9,2,1,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[1,0,5,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,3,4],
  #[9,2,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_21 : BoundedSquare 16 21 := by
  apply bounded_of_rows 8 21 w21
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w22 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 16 22 := by
  apply bounded_of_rows 8 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,3,4],
  #[5,1,4,0,0,0,3,2,2],
  #[12,3,0,0,0,0,2,3,4],
  #[2,1,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[5,1,4,0,0,0,3,2,2],
  #[13,3,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 16 24 := by
  apply bounded_of_rows 8 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 16 25 := by
  apply bounded_of_rows 8 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

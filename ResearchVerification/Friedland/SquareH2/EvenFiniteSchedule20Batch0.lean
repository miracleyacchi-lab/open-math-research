import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w22 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,3,4],
  #[4,0,4,0,0,0,3,2,2],
  #[9,3,0,0,0,0,2,3,4],
  #[1,0,5,0,0,0,3,2,2],
  #[4,6,0,0,0,0,2,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[4,0,4,0,0,0,3,2,2],
  #[9,3,0,0,0,0,2,3,4],
  #[1,0,5,0,0,0,3,2,2],
  #[5,6,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 20 22 := by
  apply bounded_of_rows 10 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w23 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[5,2,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 20 23 := by
  apply bounded_of_rows 10 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,3,4],
  #[7,1,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[7,1,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[7,1,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[7,1,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[7,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 20 24 := by
  apply bounded_of_rows 10 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,2,2],
  #[0,9,0,0,0,0,2,3,4],
  #[1,0,6,0,0,0,3,2,2],
  #[12,3,0,0,0,0,2,3,4],
  #[7,0,4,0,0,0,3,1,1],
  #[18,0,0,0,0,0,1,2,2],
  #[0,9,0,0,0,0,2,3,4],
  #[1,0,6,0,0,0,3,2,2],
  #[12,3,0,0,0,0,2,3,4],
  #[7,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 20 25 := by
  apply bounded_of_rows 10 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

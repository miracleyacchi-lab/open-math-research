import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w24 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,4,6],
  #[7,1,1,1,0,0,4,4,6],
  #[1,2,0,3,0,0,4,4,6],
  #[10,1,0,1,0,0,4,4,6],
  #[2,2,1,2,0,0,4,3,4],
  #[11,1,1,0,0,0,3,4,6],
  #[5,2,0,2,0,0,4,2,2],
  #[14,1,0,0,0,0,2,4,6],
  #[5,2,1,1,0,0,4,4,6],
  #[2,0,1,3,0,0,4,4,6],
  #[8,2,0,1,0,0,4,4,6],
  #[6,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 24 24 := by
  apply bounded_of_rows 12 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[6,1,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 24 25 := by
  apply bounded_of_rows 12 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w26 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,4,6],
  #[14,0,0,1,0,0,4,4,6],
  #[10,0,0,2,0,0,4,4,6],
  #[6,0,0,3,0,0,4,4,6],
  #[3,0,0,4,0,0,4,3,4],
  #[11,2,1,0,0,0,3,4,6],
  #[7,2,1,1,0,0,4,4,6],
  #[3,2,1,2,0,0,4,4,6],
  #[0,2,1,3,0,0,4,3,4],
  #[13,1,1,0,0,0,3,4,6],
  #[9,1,1,1,0,0,4,4,6],
  #[7,1,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 24 26 := by
  apply bounded_of_rows 12 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[14,1,1,0,0,0,3,4,6],
  #[11,2,0,1,0,0,4,4,6],
  #[11,0,0,2,0,0,4,4,6],
  #[6,1,1,2,0,0,4,4,6],
  #[3,2,0,3,0,0,4,4,6],
  #[4,0,0,4,0,0,4,2,2],
  #[15,2,0,0,0,0,2,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[10,1,1,1,0,0,4,4,6],
  #[7,2,0,2,0,0,4,4,6],
  #[9,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 24 27 := by
  apply bounded_of_rows 12 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

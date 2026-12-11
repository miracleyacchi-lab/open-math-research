import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w26 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,4,6],
  #[4,1,0,3,0,0,4,4,6],
  #[8,1,0,2,0,0,4,4,6],
  #[12,1,0,1,0,0,4,2,2],
  #[15,1,0,0,0,0,2,4,6],
  #[2,2,0,3,0,0,4,4,6],
  #[6,2,0,2,0,0,4,4,6],
  #[10,2,0,1,0,0,4,2,2],
  #[13,2,0,0,0,0,2,4,6],
  #[3,0,1,3,0,0,4,4,6],
  #[7,0,1,2,0,0,4,4,6],
  #[11,0,1,1,0,0,4,3,4],
  #[16,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 26 26 := by
  apply bounded_of_rows 13 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,4,6],
  #[7,0,0,3,0,0,4,4,6],
  #[10,1,1,1,0,0,4,2,2],
  #[14,2,0,0,0,0,2,4,6],
  #[3,2,0,3,0,0,4,4,6],
  #[11,0,0,2,0,0,4,3,4],
  #[13,1,1,0,0,0,3,4,6],
  #[2,1,1,3,0,0,4,4,6],
  #[7,2,0,2,0,0,4,4,6],
  #[14,0,0,1,0,0,4,4,6],
  #[3,0,0,4,0,0,4,4,6],
  #[6,1,1,2,0,0,4,4,6],
  #[11,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 26 27 := by
  apply bounded_of_rows 13 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w28 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,4,6],
  #[7,1,1,2,0,0,4,3,4],
  #[12,2,1,0,0,0,3,4,6],
  #[5,0,1,3,0,0,4,4,6],
  #[10,1,1,1,0,0,4,4,6],
  #[0,2,0,4,0,0,4,4,6],
  #[9,0,1,2,0,0,4,3,4],
  #[14,1,1,0,0,0,3,4,6],
  #[4,2,0,3,0,0,4,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[2,1,0,4,0,0,4,4,6],
  #[8,2,0,2,0,0,4,3,4],
  #[17,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 26 28 := by
  apply bounded_of_rows 13 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[20,0,0,0,0,0,1,4,6],
  #[9,2,0,2,0,0,4,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 26 29 := by
  apply bounded_of_rows 13 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

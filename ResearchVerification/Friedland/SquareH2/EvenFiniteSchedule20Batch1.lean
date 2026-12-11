import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w26 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,2,2],
  #[5,7,0,0,0,0,2,3,4],
  #[3,2,4,0,0,0,3,3,4],
  #[0,0,7,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,2,2],
  #[5,7,0,0,0,0,2,3,4],
  #[4,2,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,2,2],
  #[5,7,0,0,0,0,2,3,4],
  #[4,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 20 26 := by
  apply bounded_of_rows 10 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,2,2],
  #[8,6,0,0,0,0,2,3,4],
  #[8,0,4,0,0,0,3,3,4],
  #[3,0,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,2,2],
  #[8,6,0,0,0,0,2,3,4],
  #[8,0,4,0,0,0,3,3,4],
  #[3,0,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,2,2],
  #[9,6,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 20 27 := by
  apply bounded_of_rows 10 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w28 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,2],
  #[11,5,0,0,0,0,2,2,2],
  #[1,10,0,0,0,0,2,3,4],
  #[6,0,5,0,0,0,3,3,4],
  #[0,2,6,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[11,5,0,0,0,0,2,2,2],
  #[1,10,0,0,0,0,2,3,4],
  #[6,0,5,0,0,0,3,3,4],
  #[0,2,6,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 20 28 := by
  apply bounded_of_rows 10 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,2],
  #[16,3,0,0,0,0,2,2,2],
  #[10,6,0,0,0,0,2,2,2],
  #[4,9,0,0,0,0,2,3,4],
  #[10,0,4,0,0,0,3,3,4],
  #[7,0,5,0,0,0,3,3,4],
  #[4,0,6,0,0,0,3,3,4],
  #[2,0,7,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,2,2],
  #[17,3,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 20 29 := by
  apply bounded_of_rows 10 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

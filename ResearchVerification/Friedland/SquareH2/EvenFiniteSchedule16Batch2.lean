import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w26 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 16 26 := by
  apply bounded_of_rows 8 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 16 27 := by
  apply bounded_of_rows 8 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,3,4],
  #[12,1,3,0,0,0,3,3,4],
  #[2,2,6,0,0,0,3,2,2],
  #[19,2,0,0,0,0,2,3,4],
  #[11,0,4,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,3,4],
  #[18,1,1,0,0,0,3,3,4],
  #[8,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 16 29 := by
  apply bounded_of_rows 8 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[7,0,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[7,0,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[7,9,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 16 30 := by
  apply bounded_of_rows 8 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

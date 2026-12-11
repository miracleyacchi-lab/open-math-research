import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 16 42 := by
  apply bounded_of_rows 8 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 16 43 := by
  apply bounded_of_rows 8 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,3,4],
  #[1,0,14,0,0,0,3,3,4],
  #[7,0,12,0,0,0,3,3,4],
  #[13,0,10,0,0,0,3,3,4],
  #[19,0,8,0,0,0,3,3,4],
  #[25,0,6,0,0,0,3,3,4],
  #[31,0,4,0,0,0,3,3,4],
  #[37,0,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 16 49 := by
  apply bounded_of_rows 8 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,4],
  #[2,0,14,0,0,0,3,3,4],
  #[7,2,11,0,0,0,3,3,4],
  #[15,1,9,0,0,0,3,3,4],
  #[23,0,7,0,0,0,3,3,4],
  #[28,2,4,0,0,0,3,3,4],
  #[36,1,2,0,0,0,3,1,1],
  #[44,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 16 50 := by
  apply bounded_of_rows 8 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

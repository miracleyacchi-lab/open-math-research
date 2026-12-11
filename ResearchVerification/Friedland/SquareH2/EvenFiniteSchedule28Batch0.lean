import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w28 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[11,0,0,2,0,0,4,4,6],
  #[8,0,1,2,0,0,4,4,6],
  #[7,0,0,3,0,0,4,4,6],
  #[4,0,1,3,0,0,4,4,6],
  #[4,0,0,4,0,0,4,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[12,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 28 28 := by
  apply bounded_of_rows 14 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 28 29 := by
  apply bounded_of_rows 14 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,4,6],
  #[1,2,0,4,0,0,4,4,6],
  #[2,2,1,3,0,0,4,4,6],
  #[5,2,0,3,0,0,4,4,6],
  #[6,2,1,2,0,0,4,4,6],
  #[9,2,0,2,0,0,4,5,8],
  #[14,1,0,0,1,0,5,4,6],
  #[13,2,0,1,0,0,4,3,4],
  #[14,2,1,0,0,0,3,2,2],
  #[16,2,0,0,0,0,2,4,6],
  #[0,1,1,4,0,0,4,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[4,1,1,3,0,0,4,4,6],
  #[9,1,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 28 30 := by
  apply bounded_of_rows 14 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],
  #[4,1,0,4,0,0,4,5,8],
  #[12,0,0,0,2,0,5,4,6],
  #[11,0,1,2,0,0,4,5,8],
  #[17,0,0,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,4,6],
  #[4,1,0,4,0,0,4,5,8],
  #[12,0,0,0,2,0,5,4,6],
  #[11,0,1,2,0,0,4,5,8],
  #[17,0,0,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,4,6],
  #[5,1,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 28 31 := by
  apply bounded_of_rows 14 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

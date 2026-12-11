import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w34 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,4],
  #[20,1,1,0,0,0,3,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[17,0,0,2,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[9,2,0,3,0,0,4,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[4,1,1,4,0,0,4,4,6],
  #[2,2,0,5,0,0,4,3,4],
  #[22,0,1,0,0,0,3,4,6],
  #[19,1,0,1,0,0,4,4,6],
  #[14,2,1,1,0,0,4,4,6],
  #[15,0,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 26 34 := by
  apply bounded_of_rows 13 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,2,2],
  #[22,2,0,0,0,0,2,3,4],
  #[21,1,1,0,0,0,3,4,6],
  #[22,0,0,1,0,0,4,4,6],
  #[18,2,0,1,0,0,4,5,8],
  #[21,0,0,0,1,0,5,4,6],
  #[18,0,0,2,0,0,4,4,6],
  #[14,2,0,2,0,0,4,5,8],
  #[17,0,0,1,1,0,5,4,6],
  #[14,0,0,3,0,0,4,4,6],
  #[10,2,0,3,0,0,4,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[11,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 26 35 := by
  apply bounded_of_rows 13 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 26 36 := by
  apply bounded_of_rows 13 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[5,0,1,5,0,0,4,5,8],
  #[13,0,0,0,3,0,5,5,8],
  #[12,1,0,1,2,0,5,5,8],
  #[13,1,1,0,2,0,5,5,8],
  #[16,1,0,0,2,0,5,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[17,0,1,2,0,0,4,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[21,0,1,1,0,0,4,4,6],
  #[24,0,0,1,0,0,4,3,4],
  #[25,0,1,0,0,0,3,1,1],
  #[29,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 26 37 := by
  apply bounded_of_rows 13 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,8],
  #[17,1,0,1,2,0,5,5,8],
  #[24,0,1,0,1,0,5,5,8],
  #[13,0,0,0,4,0,5,5,8],
  #[19,0,0,1,2,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[11,0,1,1,3,0,5,5,8],
  #[17,0,1,2,1,0,5,5,8],
  #[25,1,0,0,1,0,5,5,8],
  #[11,0,0,3,2,0,5,5,8],
  #[18,1,1,0,2,0,5,5,8],
  #[27,0,0,0,1,0,5,5,8],
  #[13,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 26 42 := by
  apply bounded_of_rows 13 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[18,0,1,2,1,0,5,4,6],
  #[25,2,0,1,0,0,4,5,8],
  #[16,0,1,0,3,0,5,5,8],
  #[24,0,0,1,1,0,5,5,8],
  #[12,1,0,0,4,0,5,5,8],
  #[19,1,1,0,2,0,5,4,6],
  #[27,1,0,1,0,0,4,5,8],
  #[16,0,0,2,2,0,5,4,6],
  #[22,0,1,2,0,0,4,5,8],
  #[14,0,0,0,4,0,5,5,8],
  #[21,0,1,0,2,0,5,4,6],
  #[31,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 26 43 := by
  apply bounded_of_rows 13 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[20,1,1,0,2,0,5,3,4],
  #[27,2,1,0,0,0,3,5,8],
  #[18,0,1,1,2,0,5,5,8],
  #[29,0,0,0,1,0,5,5,8],
  #[15,1,1,0,3,0,5,4,6],
  #[23,0,1,2,0,0,4,5,8],
  #[13,0,1,1,3,0,5,5,8],
  #[25,0,0,0,2,0,5,2,2],
  #[32,1,0,0,0,0,2,5,8],
  #[19,0,1,2,1,0,5,4,6],
  #[30,0,0,1,0,0,4,5,8],
  #[21,0,0,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 26 44 := by
  apply bounded_of_rows 13 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,5,8],
  #[23,0,1,0,2,0,5,2,2],
  #[31,2,0,0,0,0,2,5,8],
  #[20,0,1,2,1,0,5,3,4],
  #[30,1,1,0,0,0,3,5,8],
  #[20,1,0,1,2,0,5,4,6],
  #[31,0,0,1,0,0,4,5,8],
  #[19,0,1,1,2,0,5,4,6],
  #[27,2,0,1,0,0,4,5,8],
  #[19,1,0,0,3,0,5,5,8],
  #[30,0,0,0,1,0,5,5,8],
  #[18,0,1,0,3,0,5,4,6],
  #[28,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 26 45 := by
  apply bounded_of_rows 13 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

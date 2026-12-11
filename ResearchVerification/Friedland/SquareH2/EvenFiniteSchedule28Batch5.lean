import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w48 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,5,8],
  #[19,0,0,1,3,0,5,5,8],
  #[22,0,1,2,1,0,5,5,8],
  #[28,1,1,0,1,0,5,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[16,0,1,1,3,0,5,5,8],
  #[21,0,0,3,1,0,5,5,8],
  #[27,1,0,1,1,0,5,4,6],
  #[33,0,0,1,0,0,4,5,8],
  #[15,0,0,2,3,0,5,5,8],
  #[21,1,0,0,3,0,5,5,8],
  #[28,0,0,0,2,0,5,4,6],
  #[30,0,1,1,0,0,4,5,8],
  #[13,0,1,2,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 28 48 := by
  apply bounded_of_rows 14 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,8],
  #[19,1,1,0,3,0,5,5,8],
  #[29,0,0,0,2,0,5,4,6],
  #[34,0,0,1,0,0,4,5,8],
  #[19,0,0,0,4,0,5,5,8],
  #[25,0,0,1,2,0,5,4,6],
  #[30,0,0,2,0,0,4,5,8],
  #[15,0,0,1,4,0,5,5,8],
  #[21,0,0,2,2,0,5,4,6],
  #[27,0,0,3,0,0,4,3,4],
  #[33,1,1,0,0,0,3,5,8],
  #[17,0,0,3,2,0,5,5,8],
  #[24,1,1,0,2,0,5,5,8],
  #[35,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 28 49 := by
  apply bounded_of_rows 14 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,8],
  #[22,0,1,0,3,0,5,5,8],
  #[29,1,0,1,1,0,5,2,2],
  #[37,1,0,0,0,0,2,5,8],
  #[20,1,1,0,3,0,5,4,6],
  #[28,0,0,3,0,0,4,2,2],
  #[35,2,0,0,0,0,2,5,8],
  #[19,0,1,2,2,0,5,5,8],
  #[28,0,1,1,1,0,5,3,4],
  #[36,0,1,0,0,0,3,5,8],
  #[21,0,0,1,3,0,5,5,8],
  #[30,0,0,0,2,0,5,3,4],
  #[34,1,1,0,0,0,3,5,8],
  #[20,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 28 50 := by
  apply bounded_of_rows 14 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,8],
  #[23,0,0,2,2,0,5,5,8],
  #[30,1,1,0,1,0,5,5,8],
  #[17,0,0,1,4,0,5,5,8],
  #[24,0,0,3,1,0,5,5,8],
  #[35,0,0,0,1,0,5,5,8],
  #[18,0,0,2,3,0,5,5,8],
  #[26,1,1,0,2,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[19,0,0,3,2,0,5,5,8],
  #[31,0,0,0,2,0,5,2,2],
  #[36,2,0,0,0,0,2,5,8],
  #[21,1,1,0,3,0,5,5,8],
  #[32,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 28 51 := by
  apply bounded_of_rows 14 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

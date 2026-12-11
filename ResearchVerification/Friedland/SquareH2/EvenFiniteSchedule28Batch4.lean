import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w44 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[12,1,0,0,4,0,5,5,8],
  #[12,0,1,1,3,0,5,5,8],
  #[13,1,0,1,3,0,5,5,8],
  #[13,0,1,2,2,0,5,5,8],
  #[16,0,1,0,3,0,5,5,8],
  #[17,1,0,0,3,0,5,5,8],
  #[17,0,1,1,2,0,5,5,8],
  #[18,1,0,1,2,0,5,5,8],
  #[18,0,1,2,1,0,5,5,8],
  #[21,0,1,0,2,0,5,5,8],
  #[22,1,0,0,2,0,5,5,8],
  #[22,0,1,1,1,0,5,5,8],
  #[24,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 28 44 := by
  apply bounded_of_rows 14 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[15,0,0,0,4,0,5,5,8],
  #[16,0,0,1,3,0,5,5,8],
  #[17,0,0,2,2,0,5,5,8],
  #[18,0,0,3,1,0,5,5,8],
  #[20,1,1,0,2,0,5,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[26,0,0,1,1,0,5,4,6],
  #[27,0,0,2,0,0,4,4,6],
  #[27,2,0,1,0,0,4,3,4],
  #[30,1,1,0,0,0,3,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[15,0,0,0,4,0,5,5,8],
  #[17,0,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 28 45 := by
  apply bounded_of_rows 14 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,5,8],
  #[14,0,0,3,2,0,5,5,8],
  #[19,1,0,0,3,0,5,5,8],
  #[21,1,1,0,2,0,5,5,8],
  #[25,1,0,1,1,0,5,5,8],
  #[31,0,0,0,1,0,5,3,4],
  #[32,0,1,0,0,0,3,5,8],
  #[14,1,0,0,4,0,5,5,8],
  #[16,1,1,0,3,0,5,5,8],
  #[20,1,0,1,2,0,5,5,8],
  #[26,0,0,0,2,0,5,5,8],
  #[28,0,1,0,1,0,5,4,6],
  #[31,0,0,1,0,0,4,5,8],
  #[13,1,1,0,4,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 28 46 := by
  apply bounded_of_rows 14 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,8],
  #[16,1,0,1,3,0,5,5,8],
  #[20,0,0,3,1,0,5,5,8],
  #[25,0,1,1,1,0,5,5,8],
  #[32,0,0,0,1,0,5,2,2],
  #[34,1,0,0,0,0,2,5,8],
  #[15,0,0,3,2,0,5,5,8],
  #[20,0,1,1,2,0,5,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[30,1,0,0,1,0,5,2,2],
  #[32,2,0,0,0,0,2,5,8],
  #[15,0,1,1,3,0,5,5,8],
  #[22,0,0,0,3,0,5,5,8],
  #[26,1,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 28 47 := by
  apply bounded_of_rows 14 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

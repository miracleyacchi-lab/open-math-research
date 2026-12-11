import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[12,0,0,0,4,0,5,5,8],
  #[19,0,1,1,1,0,5,5,8],
  #[10,0,1,1,3,0,5,4,6],
  #[19,0,0,3,0,0,4,5,8],
  #[10,0,0,3,2,0,5,5,8],
  #[20,1,0,1,1,0,5,5,8],
  #[11,1,0,1,3,0,5,5,8],
  #[22,0,0,1,1,0,5,5,8],
  #[13,0,0,1,3,0,5,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[11,0,1,2,2,0,5,5,8],
  #[21,1,1,0,1,0,5,5,8],
  #[13,1,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 30 42 := by
  apply bounded_of_rows 15 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[20,0,0,3,0,0,4,5,8],
  #[14,0,0,1,3,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[18,0,0,0,3,0,5,4,6],
  #[28,0,0,1,0,0,4,5,8],
  #[18,1,1,0,2,0,5,1,1],
  #[32,0,0,0,0,0,1,4,6],
  #[20,0,0,3,0,0,4,5,8],
  #[14,0,0,1,3,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[18,0,0,0,3,0,5,4,6],
  #[28,0,0,1,0,0,4,5,8],
  #[18,1,1,0,2,0,5,1,1],
  #[33,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 30 43 := by
  apply bounded_of_rows 15 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[24,0,0,1,1,0,5,5,8],
  #[16,0,0,2,2,0,5,3,4],
  #[26,2,1,0,0,0,3,5,8],
  #[21,1,0,0,2,0,5,5,8],
  #[13,1,0,1,3,0,5,5,8],
  #[28,0,0,0,1,0,5,5,8],
  #[19,0,0,1,2,0,5,5,8],
  #[11,0,0,2,3,0,5,4,6],
  #[22,0,1,2,0,0,4,5,8],
  #[17,1,0,0,3,0,5,3,4],
  #[28,1,1,0,0,0,3,5,8],
  #[23,0,0,0,2,0,5,5,8],
  #[15,0,0,1,3,0,5,4,6],
  #[27,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 30 44 := by
  apply bounded_of_rows 15 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[24,1,1,0,1,0,5,5,8],
  #[17,0,0,3,1,0,5,5,8],
  #[12,0,0,2,3,0,5,4,6],
  #[26,0,0,2,0,0,4,5,8],
  #[20,0,0,1,2,0,5,5,8],
  #[15,0,0,0,4,0,5,5,8],
  #[29,0,0,0,1,0,5,5,8],
  #[19,1,1,0,2,0,5,5,8],
  #[13,0,0,3,2,0,5,4,6],
  #[26,2,0,1,0,0,4,5,8],
  #[21,0,0,2,1,0,5,5,8],
  #[16,0,0,1,3,0,5,4,6],
  #[30,0,0,1,0,0,4,5,8],
  #[25,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 30 45 := by
  apply bounded_of_rows 15 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

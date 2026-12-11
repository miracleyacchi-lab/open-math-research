import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,4,6],
  #[24,1,0,1,0,0,4,5,8],
  #[20,1,1,0,1,0,5,5,8],
  #[18,1,0,0,2,0,5,5,8],
  #[13,0,0,3,1,0,5,5,8],
  #[10,0,1,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[19,1,0,1,1,0,5,5,8],
  #[15,1,1,0,2,0,5,5,8],
  #[13,1,0,0,3,0,5,5,8],
  #[9,0,0,3,2,0,5,4,6],
  #[26,0,0,1,0,0,4,5,8],
  #[23,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 28 40 := by
  apply bounded_of_rows 14 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],
  #[24,2,1,0,0,0,3,5,8],
  #[26,0,0,0,1,0,5,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[15,0,1,2,1,0,5,5,8],
  #[16,0,0,0,3,0,5,5,8],
  #[11,0,1,2,2,0,5,1,1],
  #[31,0,0,0,0,0,1,3,4],
  #[24,2,1,0,0,0,3,5,8],
  #[26,0,0,0,1,0,5,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[16,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 28 41 := by
  apply bounded_of_rows 14 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,2,2],
  #[28,2,0,0,0,0,2,3,4],
  #[27,1,1,0,0,0,3,4,6],
  #[28,0,0,1,0,0,4,4,6],
  #[24,2,0,1,0,0,4,5,8],
  #[27,0,0,0,1,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[22,1,1,0,1,0,5,5,8],
  #[23,0,0,1,1,0,5,4,6],
  #[20,0,0,3,0,0,4,5,8],
  #[22,0,0,0,2,0,5,5,8],
  #[19,0,0,2,1,0,5,5,8],
  #[17,1,1,0,2,0,5,5,8],
  #[20,0,0,1,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 28 42 := by
  apply bounded_of_rows 14 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[34,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 28 43 := by
  apply bounded_of_rows 14 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

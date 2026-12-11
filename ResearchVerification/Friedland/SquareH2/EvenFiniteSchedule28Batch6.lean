import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w52 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,4,6],
  #[34,0,1,1,0,0,4,5,8],
  #[20,0,1,1,3,0,5,4,6],
  #[29,0,0,3,0,0,4,5,8],
  #[15,0,0,3,3,0,5,5,8],
  #[26,1,0,1,2,0,5,4,6],
  #[37,0,0,1,0,0,4,5,8],
  #[23,0,0,1,3,0,5,4,6],
  #[30,0,1,2,0,0,4,5,8],
  #[16,0,1,2,3,0,5,5,8],
  #[27,1,1,0,2,0,5,3,4],
  #[38,0,1,0,0,0,3,5,8],
  #[25,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 28 52 := by
  apply bounded_of_rows 14 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],
  #[26,0,1,1,2,0,5,4,6],
  #[38,0,0,1,0,0,4,5,8],
  #[22,0,1,2,2,0,5,4,6],
  #[34,0,0,2,0,0,4,5,8],
  #[21,1,0,0,4,0,5,4,6],
  #[30,0,0,3,0,0,4,5,8],
  #[17,1,0,1,4,0,5,5,8],
  #[28,1,1,0,2,0,5,2,2],
  #[40,1,0,0,0,0,2,5,8],
  #[28,0,0,0,3,0,5,4,6],
  #[36,1,0,1,0,0,4,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[35,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 28 53 := by
  apply bounded_of_rows 14 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,5,8],
  #[28,1,0,1,2,0,5,2,2],
  #[41,1,0,0,0,0,2,5,8],
  #[27,0,0,3,1,0,5,2,2],
  #[39,2,0,0,0,0,2,5,8],
  #[27,0,1,1,2,0,5,3,4],
  #[40,0,1,0,0,0,3,5,8],
  #[29,0,0,0,3,0,5,3,4],
  #[38,1,1,0,0,0,3,5,8],
  #[27,1,0,0,3,0,5,3,4],
  #[36,2,1,0,0,0,3,5,8],
  #[26,0,0,2,2,0,5,4,6],
  #[39,0,0,1,0,0,4,5,8],
  #[27,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 28 54 := by
  apply bounded_of_rows 14 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,5,8],
  #[30,0,0,1,2,0,5,5,8],
  #[17,0,0,2,4,0,5,5,8],
  #[29,1,1,0,2,0,5,5,8],
  #[20,0,0,0,5,0,5,5,8],
  #[31,0,0,2,1,0,5,5,8],
  #[18,0,0,3,3,0,5,5,8],
  #[34,0,0,0,2,0,5,5,8],
  #[21,0,0,1,4,0,5,4,6],
  #[32,0,0,3,0,0,4,5,8],
  #[20,1,1,0,4,0,5,5,8],
  #[35,0,0,1,1,0,5,5,8],
  #[22,0,0,2,3,0,5,5,8],
  #[35,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 28 55 := by
  apply bounded_of_rows 14 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

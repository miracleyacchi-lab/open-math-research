import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w54 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,10],
  #[27,1,0,0,1,1,6,6,10],
  #[17,1,0,1,0,3,6,6,10],
  #[29,0,0,0,1,1,6,6,10],
  #[19,0,0,1,0,3,6,6,10],
  #[27,0,1,1,0,1,6,6,10],
  #[19,0,0,0,2,2,6,5,8],
  #[27,0,1,0,2,0,5,6,10],
  #[18,1,1,0,0,3,6,6,10],
  #[28,1,0,1,0,1,6,6,10],
  #[20,0,1,0,0,3,6,6,10],
  #[30,0,0,1,0,1,6,6,10],
  #[19,2,0,0,0,3,6,5,8],
  #[30,0,0,0,2,0,5,6,10],
  #[21,1,0,0,0,3,6,6,10],
  #[29,1,1,0,0,1,6,6,10],
  #[23,0,0,0,0,3,6,6,10],
  #[31,0,1,0,0,1,6,6,10],
  #[20,1,1,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 38 54 := by
  apply bounded_of_rows 19 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],
  #[28,0,1,0,2,0,5,6,10],
  #[22,1,0,0,0,3,6,6,10],
  #[35,0,0,0,0,1,6,6,10],
  #[23,0,1,0,2,1,6,4,6],
  #[35,1,0,1,0,0,4,6,10],
  #[29,0,0,0,0,2,6,6,10],
  #[17,0,1,0,2,2,6,6,10],
  #[29,1,0,1,0,1,6,6,10],
  #[24,0,0,0,0,3,6,5,8],
  #[31,1,1,0,1,0,5,6,10],
  #[24,1,0,1,0,2,6,4,6],
  #[37,0,0,1,0,0,4,6,10],
  #[25,1,1,0,1,1,6,6,10],
  #[18,1,0,1,0,3,6,6,10],
  #[31,0,0,1,0,1,6,6,10],
  #[20,1,1,0,1,2,6,5,8],
  #[33,0,1,0,1,0,5,6,10],
  #[27,0,0,1,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 38 55 := by
  apply bounded_of_rows 19 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w56 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[26,0,0,0,1,2,6,3,4],
  #[35,2,1,0,0,0,3,6,10],
  #[31,0,0,0,1,1,6,6,10],
  #[25,0,0,0,0,3,6,5,8],
  #[37,0,0,0,1,0,5,6,10],
  #[30,0,0,0,0,2,6,6,10],
  #[21,0,0,0,2,2,6,6,10],
  #[36,0,0,0,0,1,6,6,10],
  #[27,0,0,0,2,1,6,1,1],
  #[42,0,0,0,0,0,1,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[26,0,0,0,1,2,6,3,4],
  #[35,2,1,0,0,0,3,6,10],
  #[31,0,0,0,1,1,6,6,10],
  #[25,0,0,0,0,3,6,5,8],
  #[37,0,0,0,1,0,5,6,10],
  #[32,0,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 38 56 := by
  apply bounded_of_rows 19 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,10],
  #[33,2,0,0,0,1,6,6,10],
  #[26,1,1,0,0,2,6,6,10],
  #[22,0,0,1,0,3,6,4,6],
  #[35,0,0,2,0,0,4,6,10],
  #[27,1,1,0,1,1,6,6,10],
  #[24,1,0,0,0,3,6,4,6],
  #[37,1,0,1,0,0,4,6,10],
  #[30,0,1,1,0,1,6,6,10],
  #[25,1,0,0,1,2,6,2,2],
  #[39,2,0,0,0,0,2,6,10],
  #[32,1,1,0,0,1,6,6,10],
  #[27,0,0,1,0,2,6,6,10],
  #[19,0,1,0,2,2,6,5,8],
  #[33,1,1,0,1,0,5,6,10],
  #[29,1,0,0,0,2,6,6,10],
  #[23,0,1,0,0,3,6,4,6],
  #[36,0,1,1,0,0,4,6,10],
  #[32,1,0,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 38 57 := by
  apply bounded_of_rows 19 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

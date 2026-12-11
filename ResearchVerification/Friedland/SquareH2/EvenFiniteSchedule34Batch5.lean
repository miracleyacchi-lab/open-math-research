import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w54 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,10],
  #[25,1,1,0,0,2,6,6,10],
  #[35,0,0,0,0,1,6,6,10],
  #[19,1,1,0,0,3,6,6,10],
  #[30,0,0,0,0,2,6,5,8],
  #[34,1,0,0,1,0,5,6,10],
  #[24,0,0,0,0,3,6,6,10],
  #[29,1,0,0,1,1,6,4,6],
  #[35,1,0,1,0,0,4,6,10],
  #[23,1,0,0,1,2,6,6,10],
  #[30,1,0,1,0,1,6,3,4],
  #[38,0,1,0,0,0,3,6,10],
  #[24,1,0,1,0,2,6,6,10],
  #[32,0,1,0,0,1,6,6,10],
  #[18,1,0,1,0,3,6,6,10],
  #[27,0,1,0,0,2,6,5,8],
  #[33,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 34 54 := by
  apply bounded_of_rows 17 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,6,10],
  #[27,2,0,0,0,2,6,5,8],
  #[37,0,0,0,1,0,5,6,10],
  #[23,0,0,2,0,2,6,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[19,1,0,1,0,3,6,6,10],
  #[31,0,0,0,0,2,6,4,6],
  #[34,2,0,1,0,0,4,6,10],
  #[26,0,0,0,1,2,6,6,10],
  #[33,0,1,0,0,1,6,6,10],
  #[21,0,0,0,2,2,6,6,10],
  #[29,0,1,0,1,1,6,4,6],
  #[38,0,0,1,0,0,4,6,10],
  #[24,0,1,0,2,1,6,6,10],
  #[34,1,0,0,0,1,6,6,10],
  #[22,0,1,0,0,3,6,6,10],
  #[31,1,0,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 34 55 := by
  apply bounded_of_rows 17 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w56 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,10],
  #[32,0,0,0,0,2,6,3,4],
  #[36,2,1,0,0,0,3,6,10],
  #[28,0,0,0,2,1,6,5,8],
  #[38,0,0,0,1,0,5,6,10],
  #[27,0,0,0,1,2,6,6,10],
  #[37,0,0,0,0,1,6,6,10],
  #[26,0,0,0,0,3,6,5,8],
  #[33,0,0,0,2,0,5,6,10],
  #[22,0,0,0,2,2,6,6,10],
  #[33,0,0,0,1,1,6,1,1],
  #[43,0,0,0,0,0,1,6,10],
  #[32,0,0,0,0,2,6,3,4],
  #[36,2,1,0,0,0,3,6,10],
  #[28,0,0,0,2,1,6,5,8],
  #[38,0,0,0,1,0,5,6,10],
  #[28,0,0,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 34 56 := by
  apply bounded_of_rows 17 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[44,0,0,0,0,0,1,6,10],
  #[31,0,1,0,1,1,6,1,1],
  #[45,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 34 57 := by
  apply bounded_of_rows 17 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

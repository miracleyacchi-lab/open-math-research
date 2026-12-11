import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w56 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,6,10],
  #[19,1,0,1,0,3,6,6,10],
  #[20,1,1,0,0,3,6,6,10],
  #[23,1,0,0,0,3,6,6,10],
  #[23,0,1,0,1,2,6,6,10],
  #[26,0,0,0,1,2,6,6,10],
  #[25,1,0,1,0,2,6,6,10],
  #[26,1,1,0,0,2,6,6,10],
  #[29,1,0,0,0,2,6,6,10],
  #[29,0,1,0,1,1,6,6,10],
  #[32,0,0,0,1,1,6,6,10],
  #[31,1,0,1,0,1,6,6,10],
  #[32,1,1,0,0,1,6,6,10],
  #[35,1,0,0,0,1,6,5,8],
  #[35,0,1,0,1,0,5,5,8],
  #[38,0,0,0,1,0,5,4,6],
  #[37,1,0,1,0,0,4,3,4],
  #[39,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 36 56 := by
  apply bounded_of_rows 18 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,10],
  #[22,0,0,0,2,2,6,6,10],
  #[22,1,1,0,1,2,6,6,10],
  #[25,0,1,0,2,1,6,6,10],
  #[28,2,0,0,0,2,6,6,10],
  #[31,1,0,0,1,1,6,5,8],
  #[34,0,0,0,2,0,5,5,8],
  #[34,1,1,0,1,0,5,4,6],
  #[36,2,0,1,0,0,4,2,2],
  #[39,2,0,0,0,0,2,6,10],
  #[20,1,0,1,0,3,6,6,10],
  #[24,1,0,0,0,3,6,6,10],
  #[27,0,0,0,1,2,6,6,10],
  #[27,1,1,0,0,2,6,6,10],
  #[30,0,1,0,1,1,6,6,10],
  #[32,1,0,1,0,1,6,6,10],
  #[36,1,0,0,0,1,6,5,8],
  #[40,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 36 57 := by
  apply bounded_of_rows 18 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w58 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,10],
  #[24,0,1,0,0,3,6,6,10],
  #[26,0,1,1,0,2,6,6,10],
  #[33,0,0,0,0,2,6,6,10],
  #[35,0,0,1,0,1,6,4,6],
  #[37,0,0,2,0,0,4,3,4],
  #[41,0,1,0,0,0,3,6,10],
  #[23,0,0,1,0,3,6,6,10],
  #[25,0,0,2,0,2,6,6,10],
  #[30,0,1,0,0,2,6,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[39,0,0,0,0,1,6,4,6],
  #[40,0,0,1,0,0,4,6,10],
  #[20,0,1,1,0,3,6,6,10],
  #[27,0,0,0,0,3,6,6,10],
  #[29,0,0,1,0,2,6,6,10],
  #[31,0,0,2,0,1,6,6,10],
  #[37,0,1,0,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 36 58 := by
  apply bounded_of_rows 18 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,10],
  #[26,1,0,0,0,3,6,6,10],
  #[29,1,1,0,0,2,6,6,10],
  #[34,1,0,1,0,1,6,5,8],
  #[40,0,0,0,1,0,5,6,10],
  #[21,1,0,0,1,3,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[30,2,0,0,0,2,6,5,8],
  #[36,0,0,0,2,0,5,4,6],
  #[37,2,0,1,0,0,4,6,10],
  #[21,0,1,1,0,3,6,6,10],
  #[26,0,0,2,0,2,6,6,10],
  #[34,0,0,0,0,2,6,6,10],
  #[37,0,1,0,0,1,6,4,6],
  #[41,0,0,1,0,0,4,6,10],
  #[22,1,0,1,0,3,6,6,10],
  #[29,0,0,0,1,2,6,6,10],
  #[33,0,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 36 59 := by
  apply bounded_of_rows 18 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

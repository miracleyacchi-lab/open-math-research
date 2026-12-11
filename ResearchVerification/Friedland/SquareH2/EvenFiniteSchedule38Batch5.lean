import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w58 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,10],
  #[38,0,0,0,0,1,6,6,10],
  #[32,0,0,0,0,2,6,6,10],
  #[27,0,0,0,0,3,6,3,4],
  #[41,0,1,0,0,0,3,6,10],
  #[35,0,1,0,0,1,6,6,10],
  #[29,0,1,0,0,2,6,6,10],
  #[24,0,1,0,0,3,6,4,6],
  #[40,0,0,1,0,0,4,6,10],
  #[34,0,0,1,0,1,6,6,10],
  #[28,0,0,1,0,2,6,6,10],
  #[23,0,0,1,0,3,6,4,6],
  #[37,0,1,1,0,0,4,6,10],
  #[31,0,1,1,0,1,6,6,10],
  #[25,0,1,1,0,2,6,6,10],
  #[20,0,1,1,0,3,6,4,6],
  #[36,0,0,2,0,0,4,6,10],
  #[30,0,0,2,0,1,6,6,10],
  #[25,0,0,2,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 38 58 := by
  apply bounded_of_rows 19 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,4,6],
  #[37,0,0,2,0,0,4,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[29,0,0,1,0,2,6,6,10],
  #[25,0,1,0,0,3,6,2,2],
  #[41,2,0,0,0,0,2,5,8],
  #[35,1,1,0,1,0,5,6,10],
  #[32,1,0,0,1,1,6,6,10],
  #[26,0,1,0,2,1,6,6,10],
  #[24,0,0,0,2,2,6,3,4],
  #[40,1,1,0,0,0,3,6,10],
  #[37,1,0,0,0,1,6,6,10],
  #[31,0,1,0,1,1,6,6,10],
  #[28,0,0,0,1,2,6,6,10],
  #[22,1,0,1,0,3,6,4,6],
  #[41,0,0,1,0,0,4,6,10],
  #[36,0,1,0,0,1,6,6,10],
  #[33,0,0,0,0,2,6,6,10],
  #[26,0,0,2,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 38 59 := by
  apply bounded_of_rows 19 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w60 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,4,6],
  #[39,0,1,1,0,0,4,6,10],
  #[37,0,1,0,0,1,6,6,10],
  #[32,0,0,2,0,1,6,6,10],
  #[30,0,0,1,0,2,6,6,10],
  #[28,0,0,0,0,3,6,6,10],
  #[22,0,1,1,0,3,6,3,4],
  #[41,1,1,0,0,0,3,5,8],
  #[38,0,1,0,1,0,5,6,10],
  #[34,1,0,1,0,1,6,6,10],
  #[32,1,0,0,0,2,6,6,10],
  #[29,0,0,0,1,2,6,6,10],
  #[23,1,1,0,0,3,6,6,10],
  #[21,0,1,0,1,3,6,4,6],
  #[38,2,0,1,0,0,4,6,10],
  #[36,2,0,0,0,1,6,6,10],
  #[33,1,0,0,1,1,6,6,10],
  #[30,0,0,0,2,1,6,6,10],
  #[25,1,1,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_60 : BoundedSquare 38 60 := by
  apply bounded_of_rows 19 60 w60
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w61 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,4,6],
  #[43,0,0,1,0,0,4,4,6],
  #[39,0,0,2,0,0,4,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[34,0,1,1,0,1,6,6,10],
  #[35,0,0,0,0,2,6,6,10],
  #[31,0,0,1,0,2,6,6,10],
  #[27,0,0,2,0,2,6,6,10],
  #[26,0,1,0,0,3,6,6,10],
  #[23,0,1,1,0,3,6,1,1],
  #[47,0,0,0,0,0,1,4,6],
  #[43,0,0,1,0,0,4,4,6],
  #[39,0,0,2,0,0,4,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[34,0,1,1,0,1,6,6,10],
  #[35,0,0,0,0,2,6,6,10],
  #[31,0,0,1,0,2,6,6,10],
  #[27,0,0,2,0,2,6,6,10],
  #[27,0,1,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_61 : BoundedSquare 38 61 := by
  apply bounded_of_rows 19 61 w61
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

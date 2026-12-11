import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w60 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,10],
  #[25,1,1,0,1,2,6,6,10],
  #[31,1,1,0,1,1,6,5,8],
  #[36,1,1,0,1,0,5,6,10],
  #[21,0,1,0,1,3,6,6,10],
  #[27,0,1,0,1,2,6,6,10],
  #[33,0,1,0,1,1,6,5,8],
  #[38,0,1,0,1,0,5,6,10],
  #[21,0,0,2,0,3,6,6,10],
  #[27,0,0,2,0,2,6,6,10],
  #[33,0,0,2,0,1,6,4,6],
  #[38,0,0,2,0,0,4,6,10],
  #[22,1,0,0,1,3,6,6,10],
  #[28,1,0,0,1,2,6,6,10],
  #[34,1,0,0,1,1,6,5,8],
  #[39,1,0,0,1,0,5,6,10],
  #[24,0,0,0,1,3,6,6,10],
  #[31,0,0,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_60 : BoundedSquare 36 60 := by
  apply bounded_of_rows 18 60 w60
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w61 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,6,10],
  #[28,0,0,2,0,2,6,6,10],
  #[35,0,1,1,0,1,6,4,6],
  #[43,0,0,1,0,0,4,6,10],
  #[27,0,1,0,0,3,6,6,10],
  #[36,0,0,0,0,2,6,4,6],
  #[39,0,0,2,0,0,4,6,10],
  #[23,0,1,1,0,3,6,6,10],
  #[32,0,0,1,0,2,6,6,10],
  #[39,0,1,0,0,1,6,1,1],
  #[47,0,0,0,0,0,1,6,10],
  #[28,0,0,2,0,2,6,6,10],
  #[35,0,1,1,0,1,6,4,6],
  #[43,0,0,1,0,0,4,6,10],
  #[27,0,1,0,0,3,6,6,10],
  #[36,0,0,0,0,2,6,4,6],
  #[39,0,0,2,0,0,4,6,10],
  #[24,0,1,1,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_61 : BoundedSquare 36 61 := by
  apply bounded_of_rows 18 61 w61
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w62 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,10],
  #[32,0,0,0,1,2,6,6,10],
  #[37,1,1,0,0,1,6,6,10],
  #[21,1,1,0,1,3,6,6,10],
  #[30,0,1,0,2,1,6,6,10],
  #[38,2,0,0,0,1,6,6,10],
  #[23,0,0,2,0,3,6,6,10],
  #[33,0,0,1,0,2,6,6,10],
  #[42,0,0,0,0,1,6,6,10],
  #[26,0,0,0,1,3,6,6,10],
  #[32,1,1,0,0,2,6,5,8],
  #[40,0,1,0,1,0,5,6,10],
  #[24,0,1,0,2,2,6,6,10],
  #[33,2,0,0,0,2,6,5,8],
  #[41,1,0,0,1,0,5,6,10],
  #[27,0,0,1,0,3,6,6,10],
  #[37,0,0,0,0,2,6,4,6],
  #[42,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_62 : BoundedSquare 36 62 := by
  apply bounded_of_rows 18 62 w62
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w63 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,10],
  #[32,1,0,1,0,2,6,4,6],
  #[41,0,0,2,0,0,4,6,10],
  #[27,1,1,0,0,3,6,6,10],
  #[36,0,1,1,0,1,6,6,10],
  #[24,1,0,0,0,4,6,6,10],
  #[34,0,0,1,0,2,6,5,8],
  #[42,1,0,0,1,0,5,6,10],
  #[29,0,1,0,0,3,6,5,8],
  #[36,0,1,0,2,0,5,6,10],
  #[26,0,0,0,0,4,6,6,10],
  #[34,0,0,0,2,1,6,5,8],
  #[44,0,0,0,1,0,5,6,10],
  #[28,2,0,0,0,3,6,6,10],
  #[37,1,0,1,0,1,6,6,10],
  #[22,1,1,0,1,3,6,6,10],
  #[33,1,1,0,0,2,6,4,6],
  #[44,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_63 : BoundedSquare 36 63 := by
  apply bounded_of_rows 18 63 w63
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

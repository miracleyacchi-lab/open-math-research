import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w70 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,6,10],
  #[34,2,0,0,0,3,6,6,10],
  #[45,0,0,0,1,1,6,3,4],
  #[52,0,1,0,0,0,3,6,10],
  #[34,0,0,0,2,2,6,6,10],
  #[42,0,1,0,1,1,6,4,6],
  #[51,0,0,1,0,0,4,6,10],
  #[31,0,1,0,2,2,6,6,10],
  #[42,1,0,0,0,2,6,4,6],
  #[48,0,1,1,0,0,4,6,10],
  #[31,1,0,0,1,3,6,6,10],
  #[39,1,1,0,0,2,6,4,6],
  #[47,0,0,2,0,0,4,6,10],
  #[28,1,1,0,1,3,6,6,10],
  #[38,1,0,1,0,2,6,6,10],
  #[49,0,0,0,0,1,6,6,10],
  #[28,2,0,0,0,4,6,6,10],
  #[39,0,0,0,1,2,6,6,10],
  #[47,0,1,0,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_70 : BoundedSquare 38 70 := by
  apply bounded_of_rows 19 70 w70
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w71 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,10],
  #[35,1,1,0,1,2,6,6,10],
  #[47,0,1,0,0,1,6,6,10],
  #[29,2,0,0,0,4,6,6,10],
  #[41,0,0,1,0,2,6,5,8],
  #[51,0,0,0,1,0,5,6,10],
  #[32,0,1,1,0,3,6,6,10],
  #[43,0,1,0,1,1,6,2,2],
  #[52,2,0,0,0,0,2,6,10],
  #[37,1,0,0,0,3,6,5,8],
  #[46,0,0,0,2,0,5,6,10],
  #[28,1,1,0,0,4,6,6,10],
  #[38,0,1,0,2,1,6,4,6],
  #[48,0,0,2,0,0,4,6,10],
  #[32,1,0,0,1,3,6,6,10],
  #[45,0,0,0,0,2,6,3,4],
  #[51,1,1,0,0,0,3,6,10],
  #[36,0,1,0,0,3,6,6,10],
  #[46,1,0,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_71 : BoundedSquare 38 71 := by
  apply bounded_of_rows 19 71 w71
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w72 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,10],
  #[38,0,0,2,0,2,6,5,8],
  #[49,0,1,0,1,0,5,6,10],
  #[35,0,0,0,1,3,6,6,10],
  #[44,1,0,0,1,1,6,6,10],
  #[27,0,1,0,2,3,6,6,10],
  #[39,0,1,1,0,2,6,5,8],
  #[52,0,0,0,1,0,5,6,10],
  #[34,1,0,1,0,3,6,5,8],
  #[44,0,1,0,2,0,5,6,10],
  #[30,0,0,0,2,3,6,6,10],
  #[42,0,0,1,0,2,6,4,6],
  #[51,1,0,1,0,0,4,6,10],
  #[35,1,1,0,0,3,6,5,8],
  #[47,0,0,0,2,0,5,6,10],
  #[30,2,0,0,0,4,6,6,10],
  #[43,0,1,0,0,2,6,3,4],
  #[52,1,1,0,0,0,3,6,10],
  #[39,1,0,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_72 : BoundedSquare 38 72 := by
  apply bounded_of_rows 19 72 w72
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w73 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,6,10],
  #[42,0,0,0,1,2,6,4,6],
  #[50,2,0,1,0,0,4,6,10],
  #[38,0,1,0,0,3,6,6,10],
  #[50,1,0,0,0,1,6,6,10],
  #[34,1,0,0,1,3,6,6,10],
  #[45,0,1,1,0,1,6,6,10],
  #[30,1,1,0,0,4,6,6,10],
  #[43,2,0,0,0,2,6,1,1],
  #[58,0,0,0,0,0,1,6,10],
  #[42,0,0,0,1,2,6,4,6],
  #[50,2,0,1,0,0,4,6,10],
  #[38,0,1,0,0,3,6,6,10],
  #[50,1,0,0,0,1,6,6,10],
  #[34,1,0,0,1,3,6,6,10],
  #[45,0,1,1,0,1,6,6,10],
  #[30,1,1,0,0,4,6,6,10],
  #[43,2,0,0,0,2,6,1,1],
  #[59,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_73 : BoundedSquare 38 73 := by
  apply bounded_of_rows 19 73 w73
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

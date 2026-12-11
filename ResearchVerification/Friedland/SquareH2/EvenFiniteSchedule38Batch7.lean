import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w66 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,10],
  #[29,0,0,0,1,3,6,6,10],
  #[34,0,0,0,0,3,6,6,10],
  #[36,0,0,0,2,1,6,6,10],
  #[41,0,0,0,1,1,6,6,10],
  #[46,0,0,0,0,1,6,3,4],
  #[44,2,1,0,0,0,3,6,10],
  #[28,0,0,0,0,4,6,6,10],
  #[30,0,0,0,2,2,6,6,10],
  #[35,0,0,0,1,2,6,6,10],
  #[40,0,0,0,0,2,6,5,8],
  #[42,0,0,0,2,0,5,5,8],
  #[47,0,0,0,1,0,5,1,1],
  #[51,0,0,0,0,0,1,6,10],
  #[29,0,0,0,1,3,6,6,10],
  #[34,0,0,0,0,3,6,6,10],
  #[36,0,0,0,2,1,6,6,10],
  #[41,0,0,0,1,1,6,6,10],
  #[47,0,0,0,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_66 : BoundedSquare 38 66 := by
  apply bounded_of_rows 19 66 w66
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w67 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,6,10],
  #[28,0,1,0,2,2,6,6,10],
  #[36,0,0,0,1,2,6,6,10],
  #[39,0,0,2,0,1,6,5,8],
  #[43,1,1,0,1,0,5,2,2],
  #[50,1,0,0,0,0,2,6,10],
  #[28,0,1,1,0,3,6,6,10],
  #[34,1,0,0,1,2,6,6,10],
  #[39,0,1,0,1,1,6,6,10],
  #[47,0,0,0,0,1,6,2,2],
  #[48,2,0,0,0,0,2,6,10],
  #[30,0,0,0,1,3,6,6,10],
  #[33,0,0,2,0,2,6,6,10],
  #[37,1,1,0,1,1,6,6,10],
  #[45,1,0,0,0,1,6,3,4],
  #[49,0,1,0,0,0,3,6,10],
  #[28,1,0,0,1,3,6,6,10],
  #[33,0,1,0,1,2,6,6,10],
  #[42,0,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_67 : BoundedSquare 38 67 := by
  apply bounded_of_rows 19 67 w67
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w68 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,10],
  #[32,0,0,1,0,3,6,6,10],
  #[38,0,0,0,2,1,6,6,10],
  #[43,1,1,0,0,1,6,3,4],
  #[50,0,1,0,0,0,3,6,10],
  #[29,0,1,1,0,3,6,6,10],
  #[35,0,1,0,2,1,6,6,10],
  #[42,1,0,1,0,1,6,4,6],
  #[49,0,0,1,0,0,4,6,10],
  #[28,0,0,2,0,3,6,6,10],
  #[35,1,0,0,1,2,6,6,10],
  #[43,0,0,0,1,1,6,4,6],
  #[46,0,1,1,0,0,4,6,10],
  #[30,0,0,0,0,4,6,6,10],
  #[32,1,1,0,1,2,6,6,10],
  #[40,0,1,0,1,1,6,4,6],
  #[45,0,0,2,0,0,4,6,10],
  #[27,0,1,0,0,4,6,6,10],
  #[33,2,0,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_68 : BoundedSquare 38 68 := by
  apply bounded_of_rows 19 68 w68
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w69 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,10],
  #[32,1,1,0,0,3,6,6,10],
  #[43,0,0,0,0,2,6,5,8],
  #[47,1,0,0,1,0,5,6,10],
  #[31,0,0,0,0,4,6,6,10],
  #[36,1,0,0,1,2,6,6,10],
  #[43,1,0,1,0,1,6,3,4],
  #[51,0,1,0,0,0,3,6,10],
  #[31,1,0,1,0,3,6,6,10],
  #[40,0,1,0,0,2,6,5,8],
  #[44,1,1,0,1,0,5,6,10],
  #[28,0,1,0,0,4,6,6,10],
  #[33,1,1,0,1,2,6,6,10],
  #[44,0,0,0,1,1,6,4,6],
  #[50,0,0,1,0,0,4,6,10],
  #[32,0,0,0,1,3,6,6,10],
  #[39,0,0,1,0,2,6,6,10],
  #[44,2,0,0,0,1,6,6,10],
  #[28,0,0,1,0,4,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_69 : BoundedSquare 38 69 := by
  apply bounded_of_rows 19 69 w69
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w64 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,10],
  #[35,0,0,0,2,1,6,4,6],
  #[44,1,0,1,0,0,4,6,10],
  #[31,0,0,2,0,2,6,5,8],
  #[40,1,1,0,1,0,5,6,10],
  #[28,1,1,0,0,3,6,6,10],
  #[40,0,0,1,0,1,6,6,10],
  #[26,1,0,0,1,3,6,6,10],
  #[37,0,1,0,1,1,6,1,1],
  #[50,0,0,0,0,0,1,6,10],
  #[35,0,0,0,2,1,6,4,6],
  #[44,1,0,1,0,0,4,6,10],
  #[31,0,0,2,0,2,6,5,8],
  #[40,1,1,0,1,0,5,6,10],
  #[28,1,1,0,0,3,6,6,10],
  #[40,0,0,1,0,1,6,6,10],
  #[26,1,0,0,1,3,6,6,10],
  #[38,0,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_64 : BoundedSquare 36 64 := by
  apply bounded_of_rows 18 64 w64
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w65 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,10],
  #[37,0,1,0,0,2,6,2,2],
  #[47,2,0,0,0,0,2,6,10],
  #[36,0,0,0,2,1,6,3,4],
  #[46,1,1,0,0,0,3,6,10],
  #[34,1,0,1,0,2,6,4,6],
  #[47,0,0,1,0,0,4,6,10],
  #[33,0,1,1,0,2,6,4,6],
  #[43,2,0,1,0,0,4,6,10],
  #[33,1,0,0,1,2,6,5,8],
  #[46,0,0,0,1,0,5,6,10],
  #[32,0,1,0,1,2,6,4,6],
  #[43,0,0,2,0,0,4,6,10],
  #[34,0,0,0,0,3,6,5,8],
  #[41,1,1,0,1,0,5,6,10],
  #[30,2,0,0,0,3,6,6,10],
  #[43,1,0,0,0,1,6,6,10],
  #[30,1,1,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 36 65 := by
  apply bounded_of_rows 18 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w66 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,6,10],
  #[38,1,0,0,0,2,6,6,10],
  #[25,2,0,0,0,4,6,6,10],
  #[38,0,1,0,1,1,6,6,10],
  #[25,1,1,0,1,3,6,6,10],
  #[41,0,0,0,1,1,6,6,10],
  #[28,1,0,0,1,3,6,6,10],
  #[40,1,0,1,0,1,6,6,10],
  #[28,0,1,0,2,2,6,6,10],
  #[41,1,1,0,0,1,6,6,10],
  #[31,0,0,0,2,2,6,6,10],
  #[44,1,0,0,0,1,6,6,10],
  #[31,2,0,0,0,3,6,5,8],
  #[44,0,1,0,1,0,5,6,10],
  #[31,1,1,0,1,2,6,5,8],
  #[47,0,0,0,1,0,5,6,10],
  #[34,1,0,0,1,2,6,4,6],
  #[47,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_66 : BoundedSquare 36 66 := by
  apply bounded_of_rows 18 66 w66
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w67 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,10],
  #[37,1,1,0,1,1,6,6,10],
  #[28,0,1,0,1,3,6,6,10],
  #[43,0,0,1,0,1,6,6,10],
  #[32,0,0,0,2,2,6,5,8],
  #[45,0,1,0,1,0,5,6,10],
  #[34,0,0,2,0,2,6,3,4],
  #[46,2,1,0,0,0,3,6,10],
  #[36,1,1,0,0,2,6,6,10],
  #[27,0,1,0,0,4,6,6,10],
  #[40,1,0,0,1,1,6,6,10],
  #[31,0,0,0,1,3,6,6,10],
  #[44,0,1,0,0,1,6,6,10],
  #[32,2,0,0,0,3,6,5,8],
  #[48,0,0,0,1,0,5,6,10],
  #[35,0,1,1,0,2,6,2,2],
  #[49,2,0,0,0,0,2,6,10],
  #[40,1,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_67 : BoundedSquare 36 67 := by
  apply bounded_of_rows 18 67 w67
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

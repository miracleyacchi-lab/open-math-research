import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w62 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,10],
  #[39,2,0,0,0,1,6,6,10],
  #[32,1,1,0,0,2,6,6,10],
  #[28,0,0,1,0,3,6,4,6],
  #[43,1,0,1,0,0,4,6,10],
  #[36,0,1,1,0,1,6,6,10],
  #[30,1,0,0,1,2,6,6,10],
  #[24,0,1,0,1,3,6,5,8],
  #[39,1,1,0,1,0,5,6,10],
  #[35,1,0,0,0,2,6,6,10],
  #[29,0,1,0,0,3,6,3,4],
  #[44,1,1,0,0,0,3,6,10],
  #[39,0,0,1,0,1,6,6,10],
  #[30,0,1,0,2,1,6,6,10],
  #[27,0,0,0,1,3,6,5,8],
  #[42,1,0,0,1,0,5,6,10],
  #[36,0,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_62 : BoundedSquare 34 62 := by
  apply bounded_of_rows 17 62 w62
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w63 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,5,8],
  #[40,1,1,0,1,0,5,6,10],
  #[36,0,1,0,1,1,6,6,10],
  #[30,0,0,2,0,2,6,6,10],
  #[26,1,0,0,1,3,6,4,6],
  #[42,2,0,1,0,0,4,6,10],
  #[38,1,0,1,0,1,6,6,10],
  #[34,0,0,1,0,2,6,6,10],
  #[29,0,0,0,2,2,6,2,2],
  #[46,2,0,0,0,0,2,6,10],
  #[42,1,0,0,0,1,6,6,10],
  #[38,0,0,0,0,2,6,6,10],
  #[28,1,1,0,1,2,6,6,10],
  #[25,0,1,0,1,3,6,5,8],
  #[45,0,0,0,1,0,5,6,10],
  #[37,0,1,1,0,1,6,6,10],
  #[33,0,1,0,2,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_63 : BoundedSquare 34 63 := by
  apply bounded_of_rows 17 63 w63
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w64 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,4,6],
  #[43,0,0,2,0,0,4,6,10],
  #[38,0,1,1,0,1,6,6,10],
  #[35,0,0,1,0,2,6,6,10],
  #[30,0,1,0,0,3,6,6,10],
  #[28,0,0,0,0,4,6,4,6],
  #[44,0,1,1,0,0,4,6,10],
  #[41,0,0,1,0,1,6,6,10],
  #[36,0,1,0,0,2,6,6,10],
  #[33,0,0,0,0,3,6,6,10],
  #[26,0,0,2,0,3,6,4,6],
  #[47,0,0,1,0,0,4,6,10],
  #[42,0,1,0,0,1,6,6,10],
  #[39,0,0,0,0,2,6,6,10],
  #[31,0,0,2,0,2,6,6,10],
  #[27,0,1,1,0,3,6,3,4],
  #[49,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_64 : BoundedSquare 34 64 := by
  apply bounded_of_rows 17 64 w64
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w65 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,8],
  #[47,0,0,0,1,0,5,5,8],
  #[42,0,0,0,2,0,5,6,10],
  #[40,0,0,0,0,2,6,6,10],
  #[35,0,0,0,1,2,6,6,10],
  #[30,0,0,0,2,2,6,6,10],
  #[29,0,0,0,0,4,6,4,6],
  #[48,0,0,1,0,0,4,6,10],
  #[44,1,0,0,0,1,6,6,10],
  #[39,1,0,0,1,1,6,6,10],
  #[36,0,0,1,0,2,6,6,10],
  #[32,1,0,0,0,3,6,6,10],
  #[28,1,0,0,1,3,6,2,2],
  #[48,2,0,0,0,0,2,4,6],
  #[44,0,0,2,0,0,4,6,10],
  #[40,1,0,1,0,1,6,6,10],
  #[37,2,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 34 65 := by
  apply bounded_of_rows 17 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

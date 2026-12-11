import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w62 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,3,4],
  #[45,0,1,0,0,0,3,4,6],
  #[44,0,0,1,0,0,4,4,6],
  #[41,0,1,1,0,0,4,4,6],
  #[40,0,0,2,0,0,4,6,10],
  #[42,0,0,0,0,1,6,6,10],
  #[39,0,1,0,0,1,6,6,10],
  #[38,0,0,1,0,1,6,6,10],
  #[35,0,1,1,0,1,6,6,10],
  #[34,0,0,2,0,1,6,6,10],
  #[36,0,0,0,0,2,6,6,10],
  #[33,0,1,0,0,2,6,6,10],
  #[32,0,0,1,0,2,6,6,10],
  #[29,0,1,1,0,2,6,6,10],
  #[28,0,0,2,0,2,6,6,10],
  #[30,0,0,0,0,3,6,6,10],
  #[27,0,1,0,0,3,6,6,10],
  #[26,0,0,1,0,3,6,6,10],
  #[24,0,1,1,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_62 : BoundedSquare 38 62 := by
  apply bounded_of_rows 19 62 w62
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w63 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_63 : BoundedSquare 38 63 := by
  apply bounded_of_rows 19 63 w63
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w64 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,10],
  #[22,1,1,0,1,3,6,6,10],
  #[27,0,0,0,1,3,6,6,10],
  #[28,0,0,1,0,3,6,6,10],
  #[28,2,0,0,0,3,6,6,10],
  #[30,0,1,0,1,2,6,6,10],
  #[31,0,1,1,0,2,6,6,10],
  #[34,0,0,0,2,1,6,6,10],
  #[36,1,0,0,0,2,6,6,10],
  #[36,0,0,2,0,1,6,5,8],
  #[37,0,1,0,2,0,5,6,10],
  #[39,1,1,0,0,1,6,6,10],
  #[44,0,0,0,0,1,6,5,8],
  #[43,1,0,0,1,0,5,4,6],
  #[44,1,0,1,0,0,4,3,4],
  #[46,0,1,0,0,0,3,6,10],
  #[22,2,0,0,0,4,6,6,10],
  #[24,0,1,0,1,3,6,6,10],
  #[27,0,1,1,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_64 : BoundedSquare 38 64 := by
  apply bounded_of_rows 19 64 w64
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w65 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,10],
  #[25,0,0,2,0,3,6,6,10],
  #[29,0,0,0,2,2,6,6,10],
  #[31,0,1,0,1,2,6,6,10],
  #[35,0,0,1,0,2,6,6,10],
  #[35,1,1,0,1,1,6,6,10],
  #[39,1,0,1,0,1,6,6,10],
  #[45,0,0,0,0,1,6,4,6],
  #[43,2,0,1,0,0,4,2,2],
  #[48,1,0,0,0,0,2,6,10],
  #[25,0,1,0,1,3,6,6,10],
  #[29,0,0,1,0,3,6,6,10],
  #[29,1,1,0,1,2,6,6,10],
  #[33,1,0,1,0,2,6,6,10],
  #[39,0,0,0,0,2,6,5,8],
  #[38,0,1,0,2,0,5,6,10],
  #[43,1,0,0,0,1,6,4,6],
  #[44,0,1,1,0,0,4,2,2],
  #[48,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 38 65 := by
  apply bounded_of_rows 19 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

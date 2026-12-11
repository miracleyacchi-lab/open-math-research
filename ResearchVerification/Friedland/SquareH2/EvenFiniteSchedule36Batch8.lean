import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w68 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,10],
  #[41,1,0,0,1,1,6,6,10],
  #[31,1,0,1,0,3,6,5,8],
  #[47,1,0,0,1,0,5,6,10],
  #[36,1,0,1,0,2,6,6,10],
  #[28,0,1,0,0,4,6,6,10],
  #[42,1,0,1,0,1,6,6,10],
  #[34,0,1,0,0,3,6,4,6],
  #[48,1,0,1,0,0,4,6,10],
  #[39,0,1,0,0,2,6,6,10],
  #[27,1,1,0,1,3,6,6,10],
  #[45,0,1,0,0,1,6,6,10],
  #[33,1,1,0,1,2,6,3,4],
  #[51,0,1,0,0,0,3,6,10],
  #[38,1,1,0,1,1,6,6,10],
  #[32,0,0,0,1,3,6,5,8],
  #[44,1,1,0,1,0,5,6,10],
  #[39,0,0,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_68 : BoundedSquare 36 68 := by
  apply bounded_of_rows 18 68 w68
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w69 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,6,10],
  #[42,0,1,1,0,1,6,6,10],
  #[35,0,1,0,0,3,6,3,4],
  #[50,1,1,0,0,0,3,6,10],
  #[41,0,1,0,1,1,6,6,10],
  #[32,1,0,1,0,3,6,4,6],
  #[47,2,0,1,0,0,4,6,10],
  #[39,2,0,0,0,2,6,6,10],
  #[31,1,0,0,1,3,6,4,6],
  #[47,0,0,2,0,0,4,6,10],
  #[39,0,0,1,0,2,6,6,10],
  #[32,0,0,0,0,4,6,6,10],
  #[47,1,0,0,0,1,6,6,10],
  #[38,0,0,0,1,2,6,6,10],
  #[27,1,1,0,0,4,6,5,8],
  #[45,0,0,0,2,0,5,6,10],
  #[34,1,1,0,1,2,6,1,1],
  #[56,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_69 : BoundedSquare 36 69 := by
  apply bounded_of_rows 18 69 w69
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w70 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,10],
  #[44,1,0,1,0,1,6,6,10],
  #[34,1,1,0,1,2,6,6,10],
  #[29,0,0,1,0,4,6,6,10],
  #[45,1,1,0,0,1,6,6,10],
  #[37,1,0,0,1,2,6,6,10],
  #[30,0,1,0,0,4,6,6,10],
  #[48,1,0,0,0,1,6,6,10],
  #[37,0,1,0,2,1,6,6,10],
  #[33,0,0,0,0,4,6,5,8],
  #[48,0,1,0,1,0,5,6,10],
  #[40,0,0,0,2,1,6,6,10],
  #[31,0,0,2,0,3,6,5,8],
  #[51,0,0,0,1,0,5,6,10],
  #[40,2,0,0,0,2,6,6,10],
  #[32,0,1,1,0,3,6,4,6],
  #[50,1,0,1,0,0,4,6,10],
  #[41,1,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_70 : BoundedSquare 36 70 := by
  apply bounded_of_rows 18 70 w70
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w71 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,10],
  #[46,1,1,0,0,1,6,6,10],
  #[38,0,1,0,2,1,6,6,10],
  #[32,0,0,2,0,3,6,4,6],
  #[53,0,0,1,0,0,4,6,10],
  #[46,0,0,0,1,1,6,6,10],
  #[35,1,1,0,1,2,6,6,10],
  #[31,0,1,0,0,4,6,4,6],
  #[49,0,0,2,0,0,4,6,10],
  #[43,1,0,0,0,2,6,6,10],
  #[35,0,0,0,2,2,6,6,10],
  #[27,0,1,1,0,4,6,6,10],
  #[48,0,1,0,0,1,6,6,10],
  #[39,1,0,1,0,2,6,6,10],
  #[33,1,0,0,1,3,6,3,4],
  #[50,2,1,0,0,0,3,6,10],
  #[44,0,1,1,0,1,6,6,10],
  #[39,0,1,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_71 : BoundedSquare 36 71 := by
  apply bounded_of_rows 18 71 w71
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

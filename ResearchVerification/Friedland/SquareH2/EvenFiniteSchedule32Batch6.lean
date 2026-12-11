import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w56 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,4,6],
  #[37,0,1,1,0,0,4,6,10],
  #[35,0,1,0,0,1,6,6,10],
  #[30,0,0,2,0,1,6,6,10],
  #[28,0,0,1,0,2,6,6,10],
  #[26,0,0,0,0,3,6,6,10],
  #[20,0,1,1,0,3,6,4,6],
  #[36,2,0,1,0,0,4,6,10],
  #[34,2,0,0,0,1,6,6,10],
  #[31,1,0,0,1,1,6,6,10],
  #[28,0,0,0,2,1,6,6,10],
  #[22,1,1,0,1,2,6,6,10],
  #[20,0,1,0,2,2,6,4,6],
  #[38,1,0,1,0,0,4,6,10],
  #[36,1,0,0,0,1,6,6,10],
  #[34,0,0,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 32 56 := by
  apply bounded_of_rows 16 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,4,6],
  #[39,1,0,1,0,0,4,5,8],
  #[35,1,1,0,1,0,5,6,10],
  #[35,0,0,1,0,1,6,6,10],
  #[31,0,1,0,1,1,6,6,10],
  #[29,0,0,0,2,1,6,6,10],
  #[25,0,0,2,0,2,6,6,10],
  #[23,1,1,0,0,3,6,1,1],
  #[45,0,0,0,0,0,1,4,6],
  #[39,1,0,1,0,0,4,5,8],
  #[35,1,1,0,1,0,5,6,10],
  #[35,0,0,1,0,1,6,6,10],
  #[31,0,1,0,1,1,6,6,10],
  #[29,0,0,0,2,1,6,6,10],
  #[25,0,0,2,0,2,6,6,10],
  #[23,1,1,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 32 57 := by
  apply bounded_of_rows 16 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w58 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,3,4],
  #[41,1,1,0,0,0,3,4,6],
  #[38,2,0,1,0,0,4,4,6],
  #[38,0,0,2,0,0,4,6,10],
  #[38,1,0,0,0,1,6,5,8],
  #[36,0,0,0,2,0,5,6,10],
  #[33,0,1,1,0,1,6,6,10],
  #[32,0,1,0,1,1,6,6,10],
  #[30,2,0,0,0,2,6,6,10],
  #[30,0,0,1,0,2,6,6,10],
  #[29,0,0,0,1,2,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[25,0,1,0,0,3,6,6,10],
  #[22,1,0,1,0,3,6,6,10],
  #[22,1,0,0,1,3,6,3,4],
  #[44,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 32 58 := by
  apply bounded_of_rows 16 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,2,2],
  #[43,2,0,0,0,0,2,3,4],
  #[42,1,1,0,0,0,3,4,6],
  #[43,0,0,1,0,0,4,4,6],
  #[39,2,0,1,0,0,4,5,8],
  #[42,0,0,0,1,0,5,4,6],
  #[39,0,0,2,0,0,4,5,8],
  #[37,1,1,0,1,0,5,6,10],
  #[39,1,0,0,0,1,6,6,10],
  #[38,0,1,0,0,1,6,5,8],
  #[37,0,0,0,2,0,5,6,10],
  #[35,1,0,1,0,1,6,6,10],
  #[34,0,1,1,0,1,6,6,10],
  #[34,1,0,0,1,1,6,6,10],
  #[33,0,1,0,1,1,6,6,10],
  #[36,0,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 32 59 := by
  apply bounded_of_rows 16 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w52 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,10],
  #[31,0,1,0,0,1,6,6,10],
  #[25,0,0,1,0,2,6,3,4],
  #[37,0,1,0,0,0,3,6,10],
  #[30,0,0,1,0,1,6,6,10],
  #[22,0,1,1,0,2,6,4,6],
  #[36,0,0,1,0,0,4,6,10],
  #[27,0,1,1,0,1,6,6,10],
  #[21,0,0,2,0,2,6,4,6],
  #[33,0,1,1,0,0,4,6,10],
  #[26,0,0,2,0,1,6,6,10],
  #[23,0,0,0,0,3,6,4,6],
  #[32,0,0,2,0,0,4,6,10],
  #[28,0,0,0,0,2,6,6,10],
  #[20,0,1,0,0,3,6,6,10],
  #[35,0,0,0,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 32 52 := by
  apply bounded_of_rows 16 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,10],
  #[33,1,0,0,0,1,6,6,10],
  #[25,2,0,0,0,2,6,6,10],
  #[21,0,1,0,0,3,6,4,6],
  #[33,0,0,2,0,0,4,6,10],
  #[27,0,1,0,1,1,6,6,10],
  #[20,1,1,0,1,2,6,4,6],
  #[33,2,0,1,0,0,4,6,10],
  #[28,0,1,1,0,1,6,6,10],
  #[25,0,0,0,1,2,6,3,4],
  #[36,1,1,0,0,0,3,5,8],
  #[31,0,0,0,2,0,5,6,10],
  #[26,0,0,1,0,2,6,1,1],
  #[41,0,0,0,0,0,1,6,10],
  #[33,1,0,0,0,1,6,6,10],
  #[26,2,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 32 53 := by
  apply bounded_of_rows 16 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],
  #[34,0,1,0,1,0,5,6,10],
  #[29,1,0,0,1,1,6,6,10],
  #[23,0,1,1,0,2,6,6,10],
  #[19,1,0,1,0,3,6,4,6],
  #[34,0,0,2,0,0,4,6,10],
  #[31,0,0,0,1,1,6,6,10],
  #[23,0,1,0,2,1,6,6,10],
  #[21,0,0,1,0,3,6,5,8],
  #[35,1,0,0,1,0,5,6,10],
  #[29,0,1,1,0,1,6,6,10],
  #[24,1,0,1,0,2,6,6,10],
  #[21,0,0,0,2,2,6,5,8],
  #[37,0,0,0,1,0,5,5,8],
  #[29,0,1,0,2,0,5,6,10],
  #[28,0,0,1,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 32 54 := by
  apply bounded_of_rows 16 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,5,8],
  #[36,1,0,0,1,0,5,6,10],
  #[31,1,0,1,0,1,6,6,10],
  #[28,0,1,0,0,2,6,6,10],
  #[22,1,1,0,1,2,6,2,2],
  #[41,1,0,0,0,0,2,4,6],
  #[35,0,0,2,0,0,4,5,8],
  #[30,0,1,0,2,0,5,6,10],
  #[26,1,1,0,0,2,6,6,10],
  #[26,0,0,0,0,3,6,2,2],
  #[39,2,0,0,0,0,2,5,8],
  #[35,0,1,0,1,0,5,6,10],
  #[30,0,1,1,0,1,6,6,10],
  #[27,0,0,0,2,1,6,6,10],
  #[24,1,0,0,0,3,6,3,4],
  #[41,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 32 55 := by
  apply bounded_of_rows 16 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

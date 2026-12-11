import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,3,4],
  #[36,0,1,0,0,0,3,4,6],
  #[35,0,0,1,0,0,4,4,6],
  #[32,0,1,1,0,0,4,4,6],
  #[31,0,0,2,0,0,4,6,10],
  #[33,0,0,0,0,1,6,6,10],
  #[30,0,1,0,0,1,6,6,10],
  #[29,0,0,1,0,1,6,5,8],
  #[24,1,1,0,2,0,5,5,8],
  #[23,1,0,1,2,0,5,6,10],
  #[27,0,0,0,0,2,6,5,8],
  #[21,0,1,0,3,0,5,5,8],
  #[20,0,0,1,3,0,5,5,8],
  #[17,0,1,1,3,0,5,5,8],
  #[17,0,0,2,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 30 50 := by
  apply bounded_of_rows 15 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[41,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 30 51 := by
  apply bounded_of_rows 15 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w52 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,8],
  #[14,0,1,1,4,0,5,5,8],
  #[15,1,0,1,4,0,5,6,10],
  #[23,0,0,0,0,3,6,5,8],
  #[18,0,1,0,4,0,5,6,10],
  #[22,1,0,0,1,2,6,6,10],
  #[22,0,1,1,0,2,6,6,10],
  #[23,1,0,1,0,2,6,6,10],
  #[25,0,0,0,2,1,6,6,10],
  #[26,0,1,0,0,2,6,6,10],
  #[27,1,0,0,0,2,6,6,10],
  #[25,1,1,0,1,1,6,6,10],
  #[27,0,0,2,0,1,6,6,10],
  #[30,0,0,0,1,1,6,5,8],
  #[29,0,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 30 52 := by
  apply bounded_of_rows 15 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],
  #[15,0,0,3,3,0,5,6,10],
  #[20,1,1,0,1,2,6,6,10],
  #[25,0,0,0,1,2,6,6,10],
  #[26,0,0,1,0,2,6,6,10],
  #[26,2,0,0,0,2,6,6,10],
  #[28,0,1,0,1,1,6,6,10],
  #[29,0,1,1,0,1,6,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[34,1,0,0,0,1,6,4,6],
  #[34,0,0,2,0,0,4,4,6],
  #[34,2,0,1,0,0,4,3,4],
  #[37,1,1,0,0,0,3,1,1],
  #[41,0,0,0,0,0,1,5,8],
  #[16,0,0,3,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 30 53 := by
  apply bounded_of_rows 15 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

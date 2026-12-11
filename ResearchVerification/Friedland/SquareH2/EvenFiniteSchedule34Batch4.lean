import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,10],
  #[18,0,1,0,1,2,6,6,10],
  #[20,1,0,1,0,2,6,6,10],
  #[24,1,0,0,0,2,6,6,10],
  #[27,0,0,0,1,1,6,6,10],
  #[27,1,1,0,0,1,6,5,8],
  #[30,0,1,0,1,0,5,4,6],
  #[32,1,0,1,0,0,4,2,2],
  #[35,1,0,0,0,0,2,6,10],
  #[16,1,1,0,1,2,6,6,10],
  #[19,0,1,0,2,1,6,6,10],
  #[22,2,0,0,0,2,6,6,10],
  #[25,1,0,0,1,1,6,5,8],
  #[28,0,0,0,2,0,5,5,8],
  #[28,1,1,0,1,0,5,4,6],
  #[30,2,0,1,0,0,4,2,2],
  #[34,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 34 50 := by
  apply bounded_of_rows 17 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,6,10],
  #[20,1,0,0,1,2,6,6,10],
  #[23,2,0,0,0,2,6,5,8],
  #[26,0,1,0,2,0,5,5,8],
  #[29,1,1,0,1,0,5,3,4],
  #[31,2,1,0,0,0,3,6,10],
  #[19,1,0,0,0,3,6,6,10],
  #[21,1,0,1,0,2,6,6,10],
  #[25,0,1,0,1,1,6,6,10],
  #[28,1,1,0,0,1,6,5,8],
  #[34,0,0,0,1,0,5,2,2],
  #[36,1,0,0,0,0,2,6,10],
  #[19,0,0,2,0,2,6,6,10],
  #[24,0,1,0,0,2,6,6,10],
  #[26,0,1,1,0,1,6,6,10],
  #[33,0,0,0,0,1,6,4,6],
  #[35,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 34 51 := by
  apply bounded_of_rows 17 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w52 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,10],
  #[21,0,1,1,0,2,6,6,10],
  #[26,0,0,2,0,1,6,6,10],
  #[34,0,0,0,0,1,6,3,4],
  #[36,0,1,0,0,0,3,6,10],
  #[20,0,0,2,0,2,6,6,10],
  #[28,0,0,0,0,2,6,6,10],
  #[31,0,1,0,0,1,6,4,6],
  #[35,0,0,1,0,0,4,6,10],
  #[22,0,0,0,0,3,6,6,10],
  #[25,0,1,0,0,2,6,6,10],
  #[30,0,0,1,0,1,6,4,6],
  #[32,0,1,1,0,0,4,6,10],
  #[19,0,1,0,0,3,6,6,10],
  #[24,0,0,1,0,2,6,6,10],
  #[27,0,1,1,0,1,6,4,6],
  #[32,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 34 52 := by
  apply bounded_of_rows 17 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,10],
  #[25,0,0,1,0,2,6,5,8],
  #[31,0,0,0,2,0,5,3,4],
  #[35,1,1,0,0,0,3,6,10],
  #[24,0,0,0,1,2,6,6,10],
  #[28,0,1,1,0,1,6,4,6],
  #[32,2,0,1,0,0,4,6,10],
  #[19,1,1,0,1,2,6,6,10],
  #[27,0,1,0,1,1,6,4,6],
  #[32,0,0,2,0,0,4,6,10],
  #[20,0,1,0,0,3,6,6,10],
  #[25,2,0,0,0,2,6,6,10],
  #[33,1,0,0,0,1,6,1,1],
  #[40,0,0,0,0,0,1,6,10],
  #[25,0,0,1,0,2,6,5,8],
  #[31,0,0,0,2,0,5,3,4],
  #[37,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 34 53 := by
  apply bounded_of_rows 17 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

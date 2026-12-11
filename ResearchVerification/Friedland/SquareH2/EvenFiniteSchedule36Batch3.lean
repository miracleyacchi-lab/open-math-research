import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w48 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,5,8],
  #[25,0,0,0,2,0,5,6,10],
  #[19,0,0,0,1,2,6,5,8],
  #[27,0,1,0,1,0,5,6,10],
  #[21,0,1,0,0,2,6,4,6],
  #[31,0,0,1,0,0,4,6,10],
  #[22,1,0,0,1,1,6,6,10],
  #[16,1,0,0,0,3,6,6,10],
  #[24,1,1,0,0,1,6,6,10],
  #[17,0,1,1,0,2,6,4,6],
  #[27,0,0,2,0,0,4,6,10],
  #[20,2,0,0,0,2,6,3,4],
  #[28,2,1,0,0,0,3,6,10],
  #[24,0,0,0,1,1,6,6,10],
  #[18,0,0,0,0,3,6,6,10],
  #[26,0,1,0,0,1,6,6,10],
  #[17,0,1,0,2,1,6,5,8],
  #[30,1,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 36 48 := by
  apply bounded_of_rows 18 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,6,10],
  #[27,0,1,0,0,1,6,6,10],
  #[21,0,0,1,0,2,6,4,6],
  #[32,0,0,1,0,0,4,6,10],
  #[23,0,1,1,0,1,6,6,10],
  #[17,0,0,2,0,2,6,4,6],
  #[28,0,0,2,0,0,4,6,10],
  #[25,0,0,0,0,2,6,1,1],
  #[36,0,0,0,0,0,1,6,10],
  #[27,0,1,0,0,1,6,6,10],
  #[21,0,0,1,0,2,6,4,6],
  #[32,0,0,1,0,0,4,6,10],
  #[23,0,1,1,0,1,6,6,10],
  #[17,0,0,2,0,2,6,4,6],
  #[28,0,0,2,0,0,4,6,10],
  #[25,0,0,0,0,2,6,1,1],
  #[36,0,0,0,0,0,1,6,10],
  #[28,0,1,0,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 36 49 := by
  apply bounded_of_rows 18 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,10],
  #[31,0,0,0,0,1,6,6,10],
  #[25,0,0,0,0,2,6,6,10],
  #[20,0,0,0,0,3,6,5,8],
  #[30,1,0,0,1,0,5,6,10],
  #[24,1,0,0,1,1,6,6,10],
  #[19,1,0,0,1,2,6,4,6],
  #[31,1,0,1,0,0,4,6,10],
  #[25,1,0,1,0,1,6,6,10],
  #[20,1,0,1,0,2,6,3,4],
  #[34,0,1,0,0,0,3,6,10],
  #[28,0,1,0,0,1,6,6,10],
  #[22,0,1,0,0,2,6,6,10],
  #[17,0,1,0,0,3,6,5,8],
  #[27,1,1,0,1,0,5,6,10],
  #[21,1,1,0,1,1,6,6,10],
  #[16,1,1,0,1,2,6,5,8],
  #[33,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 36 50 := by
  apply bounded_of_rows 18 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],
  #[30,0,0,2,0,0,4,6,10],
  #[25,0,1,1,0,1,6,6,10],
  #[22,0,0,1,0,2,6,6,10],
  #[18,0,1,0,0,3,6,5,8],
  #[33,0,0,0,1,0,5,6,10],
  #[26,1,0,1,0,1,6,6,10],
  #[21,1,1,0,0,2,6,6,10],
  #[19,1,0,0,0,3,6,4,6],
  #[30,2,0,1,0,0,4,5,8],
  #[28,0,0,0,2,0,5,6,10],
  #[22,2,0,0,0,2,6,6,10],
  #[17,1,1,0,1,2,6,4,6],
  #[34,0,0,1,0,0,4,6,10],
  #[29,0,1,0,0,1,6,6,10],
  #[26,0,0,0,0,2,6,6,10],
  #[19,0,0,2,0,2,6,3,4],
  #[34,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 36 51 := by
  apply bounded_of_rows 18 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

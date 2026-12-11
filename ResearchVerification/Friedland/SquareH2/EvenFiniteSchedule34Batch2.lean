import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,6,10],
  #[22,1,0,0,0,1,6,6,10],
  #[15,2,0,0,0,2,6,4,6],
  #[24,1,0,1,0,0,4,5,8],
  #[17,0,1,0,2,0,5,6,10],
  #[12,0,1,1,0,2,6,5,8],
  #[20,1,1,0,1,0,5,6,10],
  #[19,0,0,0,0,2,6,3,4],
  #[23,2,1,0,0,0,3,6,10],
  #[20,0,0,1,0,1,6,6,10],
  #[13,1,0,1,0,2,6,4,6],
  #[22,0,0,2,0,0,4,6,10],
  #[17,0,1,0,1,1,6,3,4],
  #[27,0,1,0,0,0,3,6,10],
  #[19,1,1,0,0,1,6,6,10],
  #[15,0,0,0,2,1,6,5,8],
  #[27,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 34 42 := by
  apply bounded_of_rows 17 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[18,0,1,0,1,1,6,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[18,0,1,0,1,1,6,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[18,0,1,0,1,1,6,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[18,0,1,0,1,1,6,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[18,0,1,0,1,1,6,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[22,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 34 43 := by
  apply bounded_of_rows 17 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,8],
  #[25,1,0,0,1,0,5,6,10],
  #[20,1,0,1,0,1,6,6,10],
  #[18,0,1,0,0,2,6,2,2],
  #[30,1,0,0,0,0,2,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[19,0,1,0,2,0,5,6,10],
  #[16,1,1,0,0,2,6,2,2],
  #[28,2,0,0,0,0,2,5,8],
  #[24,0,1,0,1,0,5,6,10],
  #[19,0,1,1,0,1,6,6,10],
  #[17,0,0,0,2,1,6,3,4],
  #[29,0,1,0,0,0,3,5,8],
  #[22,1,1,0,1,0,5,6,10],
  #[21,0,0,0,1,1,6,6,10],
  #[17,0,0,1,0,2,6,3,4],
  #[28,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 34 44 := by
  apply bounded_of_rows 17 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,6],
  #[25,2,0,1,0,0,4,6,10],
  #[25,1,0,0,0,1,6,6,10],
  #[20,0,1,1,0,1,6,6,10],
  #[17,2,0,0,0,2,6,6,10],
  #[17,0,0,0,1,2,6,3,4],
  #[28,1,1,0,0,0,3,4,6],
  #[25,0,0,2,0,0,4,5,8],
  #[23,0,0,0,2,0,5,6,10],
  #[19,0,1,0,1,1,6,6,10],
  #[18,0,0,1,0,2,6,1,1],
  #[33,0,0,0,0,0,1,4,6],
  #[25,2,0,1,0,0,4,6,10],
  #[25,1,0,0,0,1,6,6,10],
  #[20,0,1,1,0,1,6,6,10],
  #[17,2,0,0,0,2,6,6,10],
  #[18,0,0,0,1,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 34 45 := by
  apply bounded_of_rows 17 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w46 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,3,4],
  #[27,2,1,0,0,0,3,5,8],
  #[29,0,0,0,1,0,5,6,10],
  #[28,0,0,0,0,1,6,5,8],
  #[24,0,0,0,2,0,5,6,10],
  #[23,0,0,0,1,1,6,6,10],
  #[22,0,0,0,0,2,6,6,10],
  #[18,0,0,0,2,1,6,6,10],
  #[18,0,0,0,1,2,6,1,1],
  #[34,0,0,0,0,0,1,3,4],
  #[27,2,1,0,0,0,3,5,8],
  #[29,0,0,0,1,0,5,6,10],
  #[28,0,0,0,0,1,6,5,8],
  #[24,0,0,0,2,0,5,6,10],
  #[23,0,0,0,1,1,6,6,10],
  #[22,0,0,0,0,2,6,6,10],
  #[20,0,0,0,2,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 34 46 := by
  apply bounded_of_rows 17 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,2,2],
  #[31,2,0,0,0,0,2,3,4],
  #[30,1,1,0,0,0,3,4,6],
  #[31,0,0,1,0,0,4,4,6],
  #[27,2,0,1,0,0,4,5,8],
  #[30,0,0,0,1,0,5,4,6],
  #[27,0,0,2,0,0,4,5,8],
  #[25,1,1,0,1,0,5,6,10],
  #[27,1,0,0,0,1,6,6,10],
  #[26,0,1,0,0,1,6,5,8],
  #[25,0,0,0,2,0,5,6,10],
  #[23,1,0,1,0,1,6,6,10],
  #[22,0,1,1,0,1,6,6,10],
  #[22,1,0,0,1,1,6,6,10],
  #[21,0,1,0,1,1,6,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[21,2,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 34 47 := by
  apply bounded_of_rows 17 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 34 48 := by
  apply bounded_of_rows 17 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,6,10],
  #[19,0,0,0,0,3,6,6,10],
  #[17,0,0,2,0,2,6,6,10],
  #[18,0,1,1,0,2,6,6,10],
  #[21,0,0,1,0,2,6,6,10],
  #[22,0,1,0,0,2,6,6,10],
  #[25,0,0,0,0,2,6,6,10],
  #[23,0,0,2,0,1,6,6,10],
  #[24,0,1,1,0,1,6,6,10],
  #[27,0,0,1,0,1,6,6,10],
  #[28,0,1,0,0,1,6,6,10],
  #[31,0,0,0,0,1,6,4,6],
  #[29,0,0,2,0,0,4,4,6],
  #[30,0,1,1,0,0,4,4,6],
  #[33,0,0,1,0,0,4,3,4],
  #[34,0,1,0,0,0,3,1,1],
  #[37,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 34 49 := by
  apply bounded_of_rows 17 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

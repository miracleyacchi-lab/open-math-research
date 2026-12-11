import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w44 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,6,10],
  #[18,1,0,0,0,2,6,6,10],
  #[21,1,1,0,0,1,6,4,6],
  #[25,1,0,1,0,0,4,6,10],
  #[13,0,1,0,2,1,6,6,10],
  #[19,1,0,0,1,1,6,5,8],
  #[22,1,1,0,1,0,5,2,2],
  #[27,2,0,0,0,0,2,6,10],
  #[17,0,1,0,0,2,6,6,10],
  #[22,0,0,1,0,1,6,4,6],
  #[24,0,1,1,0,0,4,6,10],
  #[15,0,0,0,1,2,6,6,10],
  #[18,0,1,0,1,1,6,6,10],
  #[24,1,0,0,0,1,6,3,4],
  #[26,1,1,0,0,0,3,6,10],
  #[16,0,0,0,2,1,6,5,8],
  #[19,0,1,0,2,0,5,5,8],
  #[26,1,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 36 44 := by
  apply bounded_of_rows 18 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,6,10],
  #[17,1,1,0,1,1,6,5,8],
  #[22,1,1,0,1,0,5,6,10],
  #[13,0,1,0,1,2,6,6,10],
  #[19,0,1,0,1,1,6,5,8],
  #[24,0,1,0,1,0,5,6,10],
  #[13,0,0,2,0,2,6,6,10],
  #[19,0,0,2,0,1,6,4,6],
  #[24,0,0,2,0,0,4,6,10],
  #[14,1,0,0,1,2,6,6,10],
  #[20,1,0,0,1,1,6,5,8],
  #[25,1,0,0,1,0,5,6,10],
  #[16,0,0,0,1,2,6,6,10],
  #[22,0,0,0,1,1,6,5,8],
  #[27,0,0,0,1,0,5,6,10],
  #[14,0,1,1,0,2,6,6,10],
  #[20,0,1,1,0,1,6,4,6],
  #[26,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 36 45 := by
  apply bounded_of_rows 18 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,6,10],
  #[21,1,0,0,1,1,6,4,6],
  #[27,1,0,1,0,0,4,6,10],
  #[19,0,1,0,0,2,6,5,8],
  #[23,1,1,0,1,0,5,6,10],
  #[17,0,0,0,1,2,6,6,10],
  #[24,0,0,1,0,1,6,2,2],
  #[29,2,0,0,0,0,2,6,10],
  #[20,0,1,0,1,1,6,4,6],
  #[26,0,1,1,0,0,4,6,10],
  #[18,0,0,0,2,1,6,6,10],
  #[25,1,0,0,0,1,6,6,10],
  #[14,0,0,2,0,2,6,5,8],
  #[21,0,1,0,2,0,5,3,4],
  #[28,1,1,0,0,0,3,6,10],
  #[22,0,0,0,0,2,6,5,8],
  #[26,1,0,0,1,0,5,6,10],
  #[17,1,0,1,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 36 46 := by
  apply bounded_of_rows 18 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[22,0,1,0,2,0,5,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[23,0,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 36 47 := by
  apply bounded_of_rows 18 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w46 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,8],
  #[24,1,0,0,2,0,5,5,8],
  #[14,0,0,2,3,0,5,4,6],
  #[24,0,0,3,0,0,4,5,8],
  #[15,0,1,1,3,0,5,4,6],
  #[25,0,1,2,0,0,4,5,8],
  #[18,0,0,1,3,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[19,0,1,0,3,0,5,4,6],
  #[29,0,1,1,0,0,4,5,8],
  #[22,0,0,0,3,0,5,4,6],
  #[32,0,0,1,0,0,4,5,8],
  #[22,1,0,1,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 26 46 := by
  apply bounded_of_rows 13 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[18,0,0,0,4,0,5,5,8],
  #[27,1,1,0,1,0,5,5,8],
  #[18,1,1,0,3,0,5,4,6],
  #[29,2,0,1,0,0,4,5,8],
  #[21,0,0,3,1,0,5,2,2],
  #[33,2,0,0,0,0,2,5,8],
  #[24,0,0,2,1,0,5,5,8],
  #[15,0,0,2,3,0,5,5,8],
  #[28,0,0,1,1,0,5,5,8],
  #[19,0,0,1,3,0,5,5,8],
  #[33,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 26 47 := by
  apply bounded_of_rows 13 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],
  #[26,0,0,3,0,0,4,5,8],
  #[20,0,0,1,3,0,5,4,6],
  #[32,1,0,1,0,0,4,5,8],
  #[22,0,1,2,1,0,5,5,8],
  #[16,0,1,0,4,0,5,5,8],
  #[28,1,1,0,1,0,5,5,8],
  #[21,0,0,2,2,0,5,3,4],
  #[35,0,1,0,0,0,3,5,8],
  #[26,1,0,0,2,0,5,5,8],
  #[17,0,1,1,3,0,5,5,8],
  #[33,0,0,0,1,0,5,5,8],
  #[23,0,0,3,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 26 48 := by
  apply bounded_of_rows 13 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,8],
  #[28,1,0,1,1,0,5,5,8],
  #[20,1,1,0,3,0,5,3,4],
  #[36,0,1,0,0,0,3,5,8],
  #[29,0,0,0,2,0,5,5,8],
  #[19,1,0,1,3,0,5,4,6],
  #[35,0,0,1,0,0,4,5,8],
  #[26,0,1,0,2,0,5,5,8],
  #[20,0,0,0,4,0,5,4,6],
  #[32,0,1,1,0,0,4,5,8],
  #[25,0,0,1,2,0,5,5,8],
  #[17,0,1,0,4,0,5,4,6],
  #[32,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 26 49 := by
  apply bounded_of_rows 13 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w38 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[5,2,0,5,0,0,4,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[16,0,0,2,1,0,5,5,8],
  #[18,1,0,1,1,0,5,4,6],
  #[21,0,0,2,0,0,4,4,6],
  #[23,1,0,1,0,0,4,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[4,1,1,5,0,0,4,5,8],
  #[12,0,1,1,2,0,5,5,8],
  #[14,1,1,0,2,0,5,5,8],
  #[17,0,1,1,1,0,5,5,8],
  #[20,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 26 38 := by
  apply bounded_of_rows 13 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[8,1,0,5,0,0,4,5,8],
  #[15,1,1,0,2,0,5,5,8],
  #[19,1,0,1,1,0,5,5,8],
  #[25,0,0,0,1,0,5,3,4],
  #[26,0,1,0,0,0,3,4,6],
  #[5,1,1,5,0,0,4,5,8],
  #[14,1,0,1,2,0,5,5,8],
  #[20,0,0,0,2,0,5,5,8],
  #[22,0,1,0,1,0,5,4,6],
  #[25,0,0,1,0,0,4,4,6],
  #[4,1,0,6,0,0,4,5,8],
  #[16,0,0,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 26 39 := by
  apply bounded_of_rows 13 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,8],
  #[16,0,0,0,3,0,5,5,8],
  #[19,1,0,0,2,0,5,4,6],
  #[23,0,0,2,0,0,4,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[13,0,1,0,3,0,5,5,8],
  #[16,1,1,0,2,0,5,4,6],
  #[20,0,1,2,0,0,4,4,6],
  #[26,0,0,1,0,0,4,4,6],
  #[7,0,0,6,0,0,4,5,8],
  #[15,1,0,1,2,0,5,4,6],
  #[19,0,0,3,0,0,4,4,6],
  #[24,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 26 40 := by
  apply bounded_of_rows 13 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,8],
  #[15,0,0,3,1,0,5,5,8],
  #[23,0,0,1,1,0,5,3,4],
  #[26,1,1,0,0,0,3,5,8],
  #[14,0,0,2,2,0,5,5,8],
  #[22,0,0,0,2,0,5,4,6],
  #[23,2,0,1,0,0,4,5,8],
  #[13,0,0,1,3,0,5,5,8],
  #[17,1,1,0,2,0,5,4,6],
  #[24,0,0,2,0,0,4,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[15,0,0,3,1,0,5,5,8],
  #[24,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 26 41 := by
  apply bounded_of_rows 13 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

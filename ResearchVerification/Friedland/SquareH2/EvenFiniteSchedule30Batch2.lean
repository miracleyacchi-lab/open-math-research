import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w38 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],
  #[11,0,0,3,1,0,5,5,8],
  #[16,0,1,1,1,0,5,5,8],
  #[23,0,0,0,1,0,5,2,2],
  #[25,1,0,0,0,0,2,5,8],
  #[11,0,1,1,2,0,5,5,8],
  #[18,0,0,0,2,0,5,5,8],
  #[21,1,0,0,1,0,5,2,2],
  #[23,2,0,0,0,0,2,5,8],
  #[13,0,0,0,3,0,5,5,8],
  #[16,1,0,0,2,0,5,4,6],
  #[20,0,0,2,0,0,4,3,4],
  #[24,0,1,0,0,0,3,5,8],
  #[11,1,0,0,3,0,5,5,8],
  #[16,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 30 38 := by
  apply bounded_of_rows 15 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,8],
  #[15,0,0,1,2,0,5,5,8],
  #[19,1,1,0,1,0,5,2,2],
  #[24,2,0,0,0,0,2,5,8],
  #[12,0,0,3,1,0,5,5,8],
  #[20,0,0,1,1,0,5,3,4],
  #[23,1,1,0,0,0,3,5,8],
  #[14,0,0,0,3,0,5,4,6],
  #[17,0,0,3,0,0,4,4,6],
  #[24,0,0,1,0,0,4,5,8],
  #[11,0,0,2,2,0,5,5,8],
  #[19,0,0,0,2,0,5,4,6],
  #[20,2,0,1,0,0,4,5,8],
  #[9,1,1,0,3,0,5,5,8],
  #[17,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 30 39 := by
  apply bounded_of_rows 15 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,5,8],
  #[15,1,1,0,2,0,5,4,6],
  #[22,0,1,1,0,0,4,5,8],
  #[12,0,1,0,3,0,5,4,6],
  #[18,0,0,3,0,0,4,3,4],
  #[26,0,1,0,0,0,3,5,8],
  #[14,1,0,1,2,0,5,4,6],
  #[21,0,0,2,0,0,4,5,8],
  #[11,0,0,1,3,0,5,5,8],
  #[18,1,0,0,2,0,5,4,6],
  #[25,0,0,1,0,0,4,5,8],
  #[15,0,0,0,3,0,5,4,6],
  #[19,0,1,2,0,0,4,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[16,1,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 30 40 := by
  apply bounded_of_rows 15 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,8],
  #[18,0,0,2,1,0,5,3,4],
  #[25,1,1,0,0,0,3,5,8],
  #[17,0,0,1,2,0,5,4,6],
  #[22,2,0,1,0,0,4,5,8],
  #[16,0,0,0,3,0,5,4,6],
  #[22,0,0,2,0,0,4,5,8],
  #[11,1,1,0,3,0,5,5,8],
  #[21,0,0,1,1,0,5,5,8],
  #[9,0,0,3,2,0,5,5,8],
  #[21,0,0,0,2,0,5,2,2],
  #[26,2,0,0,0,0,2,5,8],
  #[16,1,1,0,2,0,5,4,6],
  #[26,0,0,1,0,0,4,5,8],
  #[15,0,0,3,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 30 41 := by
  apply bounded_of_rows 15 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

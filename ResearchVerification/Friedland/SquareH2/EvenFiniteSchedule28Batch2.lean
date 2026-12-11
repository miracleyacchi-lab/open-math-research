import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[11,0,1,2,1,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[17,0,0,0,2,0,5,1,1],
  #[26,0,0,0,0,0,1,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[11,0,1,2,1,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[18,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 28 36 := by
  apply bounded_of_rows 14 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],
  #[19,0,1,0,1,0,5,5,8],
  #[14,0,0,1,2,0,5,3,4],
  #[24,0,1,0,0,0,3,5,8],
  #[18,0,0,1,1,0,5,5,8],
  #[11,0,1,1,2,0,5,4,6],
  #[23,0,0,1,0,0,4,5,8],
  #[15,0,1,1,1,0,5,5,8],
  #[10,0,0,2,2,0,5,4,6],
  #[20,0,1,1,0,0,4,5,8],
  #[14,0,0,2,1,0,5,5,8],
  #[7,0,1,2,2,0,5,4,6],
  #[19,0,0,2,0,0,4,5,8],
  #[13,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 28 37 := by
  apply bounded_of_rows 14 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,8],
  #[21,1,0,0,1,0,5,5,8],
  #[15,0,0,2,1,0,5,5,8],
  #[11,0,1,0,3,0,5,4,6],
  #[22,1,0,1,0,0,4,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[12,0,1,1,2,0,5,3,4],
  #[25,0,1,0,0,0,3,5,8],
  #[18,1,1,0,1,0,5,5,8],
  #[12,0,1,2,1,0,5,5,8],
  #[10,0,0,1,3,0,5,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[16,1,0,0,2,0,5,5,8],
  #[12,0,0,2,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 28 38 := by
  apply bounded_of_rows 14 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[22,0,1,1,0,0,4,4,6],
  #[17,0,0,3,0,0,4,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[11,0,0,1,3,0,5,4,6],
  #[23,1,0,1,0,0,4,5,8],
  #[20,0,0,1,1,0,5,5,8],
  #[13,0,1,2,1,0,5,5,8],
  #[10,1,1,0,3,0,5,3,4],
  #[22,2,1,0,0,0,3,5,8],
  #[19,1,1,0,1,0,5,5,8],
  #[16,0,1,0,2,0,5,5,8],
  #[12,0,0,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 28 39 := by
  apply bounded_of_rows 14 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

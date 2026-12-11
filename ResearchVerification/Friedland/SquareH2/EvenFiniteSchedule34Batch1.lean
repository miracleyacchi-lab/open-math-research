import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w38 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,5,8],
  #[11,1,0,1,2,0,5,6,10],
  #[17,2,0,0,0,1,6,4,6],
  #[20,1,0,1,0,0,4,5,8],
  #[7,1,1,0,3,0,5,6,10],
  #[14,0,1,1,0,1,6,5,8],
  #[17,1,1,0,1,0,5,3,4],
  #[21,1,1,0,0,0,3,5,8],
  #[10,1,0,0,3,0,5,6,10],
  #[17,0,0,1,0,1,6,5,8],
  #[20,1,0,0,1,0,5,2,2],
  #[24,1,0,0,0,0,2,5,8],
  #[10,0,0,3,1,0,5,6,10],
  #[18,0,1,0,0,1,6,4,6],
  #[18,2,0,1,0,0,4,5,8],
  #[6,0,1,2,2,0,5,6,10],
  #[17,0,0,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 34 38 := by
  apply bounded_of_rows 17 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],
  #[13,1,1,0,2,0,5,5,8],
  #[22,0,0,0,1,0,5,5,8],
  #[8,1,1,0,3,0,5,5,8],
  #[18,0,0,0,2,0,5,4,6],
  #[23,0,0,1,0,0,4,5,8],
  #[13,0,0,0,3,0,5,6,10],
  #[20,1,0,0,0,1,6,2,2],
  #[23,2,0,0,0,0,2,5,8],
  #[14,0,0,1,2,0,5,4,6],
  #[19,0,0,2,0,0,4,5,8],
  #[9,0,0,1,3,0,5,6,10],
  #[16,1,0,1,0,1,6,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[10,0,0,2,2,0,5,6,10],
  #[19,0,1,0,0,1,6,3,4],
  #[24,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 34 39 := by
  apply bounded_of_rows 17 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,6,10],
  #[17,1,0,1,0,1,6,3,4],
  #[21,2,1,0,0,0,3,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[11,0,0,2,2,0,5,6,10],
  #[22,0,0,0,0,1,6,5,8],
  #[8,1,0,1,3,0,5,5,8],
  #[19,0,0,0,2,0,5,3,4],
  #[25,0,1,0,0,0,3,6,10],
  #[18,0,0,0,1,1,6,4,6],
  #[20,2,0,1,0,0,4,6,10],
  #[17,0,0,0,0,2,6,5,8],
  #[20,0,1,0,1,0,5,5,8],
  #[8,0,1,2,2,0,5,6,10],
  #[20,0,1,0,0,1,6,2,2],
  #[27,1,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 34 40 := by
  apply bounded_of_rows 17 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,6,10],
  #[18,1,1,0,0,1,6,5,8],
  #[8,0,0,3,2,0,5,6,10],
  #[19,2,0,0,0,1,6,6,10],
  #[14,0,0,1,0,2,6,6,10],
  #[23,0,0,0,0,1,6,6,10],
  #[13,1,1,0,0,2,6,5,8],
  #[21,0,1,0,1,0,5,6,10],
  #[14,2,0,0,0,2,6,5,8],
  #[22,1,0,0,1,0,5,6,10],
  #[18,0,0,0,0,2,6,4,6],
  #[22,0,1,1,0,0,4,6,10],
  #[16,0,1,0,1,1,6,4,6],
  #[23,1,0,1,0,0,4,6,10],
  #[17,1,0,0,1,1,6,3,4],
  #[22,2,1,0,0,0,3,6,10],
  #[18,0,1,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 34 41 := by
  apply bounded_of_rows 17 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

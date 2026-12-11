import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,6,10],
  #[18,0,0,0,0,1,6,6,10],
  #[13,0,0,0,0,2,6,5,8],
  #[19,0,0,0,1,0,5,6,10],
  #[14,0,0,0,1,1,6,3,4],
  #[17,2,1,0,0,0,3,5,8],
  #[15,0,0,0,2,0,5,1,1],
  #[24,0,0,0,0,0,1,6,10],
  #[18,0,0,0,0,1,6,6,10],
  #[13,0,0,0,0,2,6,5,8],
  #[19,0,0,0,1,0,5,6,10],
  #[14,0,0,0,1,1,6,3,4],
  #[17,2,1,0,0,0,3,5,8],
  #[15,0,0,0,2,0,5,1,1],
  #[24,0,0,0,0,0,1,6,10],
  #[18,0,0,0,0,1,6,6,10],
  #[13,0,0,0,0,2,6,5,8],
  #[21,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 36 36 := by
  apply bounded_of_rows 18 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[13,0,1,1,0,1,6,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[13,0,1,1,0,1,6,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[13,0,1,1,0,1,6,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[13,0,1,1,0,1,6,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[13,0,1,1,0,1,6,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[14,0,1,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 36 37 := by
  apply bounded_of_rows 18 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[19,0,1,1,0,0,4,6,10],
  #[17,0,1,0,0,1,6,6,10],
  #[12,0,0,2,0,1,6,6,10],
  #[11,0,0,1,0,2,6,4,6],
  #[18,2,0,1,0,0,4,6,10],
  #[16,2,0,0,0,1,6,6,10],
  #[13,1,0,0,1,1,6,6,10],
  #[11,0,0,0,2,1,6,4,6],
  #[20,1,0,1,0,0,4,6,10],
  #[18,1,0,0,0,1,6,6,10],
  #[15,0,0,0,1,1,6,6,10],
  #[10,1,1,0,0,2,6,4,6],
  #[22,0,0,1,0,0,4,6,10],
  #[20,0,0,0,0,1,6,6,10],
  #[13,0,1,1,0,1,6,6,10],
  #[12,0,1,0,0,2,6,3,4],
  #[20,2,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 36 38 := by
  apply bounded_of_rows 18 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[23,0,0,1,0,0,4,4,6],
  #[19,0,0,2,0,0,4,6,10],
  #[18,0,1,0,0,1,6,6,10],
  #[14,0,1,1,0,1,6,6,10],
  #[15,0,0,0,0,2,6,6,10],
  #[12,0,0,1,0,2,6,3,4],
  #[22,1,1,0,0,0,3,5,8],
  #[22,0,0,0,1,0,5,6,10],
  #[19,1,0,0,0,1,6,6,10],
  #[15,1,0,1,0,1,6,6,10],
  #[13,0,1,0,1,1,6,6,10],
  #[11,1,1,0,0,2,6,2,2],
  #[23,2,0,0,0,0,2,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[17,1,1,0,1,0,5,5,8],
  #[17,0,0,0,2,0,5,6,10],
  #[15,1,0,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 36 39 := by
  apply bounded_of_rows 18 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

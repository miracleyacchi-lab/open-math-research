import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,6,10],
  #[21,1,0,0,0,1,6,6,10],
  #[14,2,0,0,0,2,6,4,6],
  #[23,1,0,1,0,0,4,5,8],
  #[16,0,1,0,2,0,5,6,10],
  #[11,0,1,1,0,2,6,5,8],
  #[19,1,1,0,1,0,5,6,10],
  #[18,0,0,0,0,2,6,3,4],
  #[22,2,1,0,0,0,3,6,10],
  #[19,0,0,1,0,1,6,6,10],
  #[12,1,0,1,0,2,6,4,6],
  #[21,0,0,2,0,0,4,6,10],
  #[16,0,1,0,1,1,6,3,4],
  #[26,0,1,0,0,0,3,6,10],
  #[18,1,1,0,0,1,6,6,10],
  #[14,0,0,0,2,1,6,5,8],
  #[24,0,0,0,1,0,5,6,10],
  #[17,1,0,0,1,1,6,2,2],
  #[28,1,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 38 42 := by
  apply bounded_of_rows 19 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,8],
  #[22,0,1,0,1,0,5,6,10],
  #[17,1,0,0,1,1,6,6,10],
  #[12,0,1,1,0,2,6,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[17,0,1,0,2,0,5,6,10],
  #[15,0,0,1,0,2,6,4,6],
  #[24,1,0,1,0,0,4,5,8],
  #[20,0,0,0,2,0,5,6,10],
  #[16,0,1,0,0,2,6,3,4],
  #[25,1,1,0,0,0,3,6,10],
  #[20,2,0,0,0,1,6,6,10],
  #[19,0,0,0,0,2,6,2,2],
  #[28,1,0,0,0,0,2,5,8],
  #[20,1,1,0,1,0,5,6,10],
  #[16,0,0,2,0,1,6,6,10],
  #[14,0,0,0,1,2,6,5,8],
  #[23,1,0,0,1,0,5,6,10],
  #[18,0,1,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 38 43 := by
  apply bounded_of_rows 19 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,4,6],
  #[24,0,1,1,0,0,4,6,10],
  #[22,0,1,0,0,1,6,6,10],
  #[17,0,0,2,0,1,6,6,10],
  #[16,0,0,1,0,2,6,2,2],
  #[27,2,0,0,0,0,2,5,8],
  #[24,1,0,0,1,0,5,5,8],
  #[21,0,0,0,2,0,5,6,10],
  #[15,1,1,0,1,1,6,6,10],
  #[13,0,1,0,2,1,6,3,4],
  #[26,1,1,0,0,0,3,5,8],
  #[23,0,1,0,1,0,5,6,10],
  #[19,1,0,1,0,1,6,6,10],
  #[17,1,0,0,0,2,6,6,10],
  #[15,0,0,0,1,2,6,4,6],
  #[27,0,0,1,0,0,4,6,10],
  #[25,0,0,0,0,1,6,6,10],
  #[18,0,1,1,0,1,6,6,10],
  #[18,0,1,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 38 44 := by
  apply bounded_of_rows 19 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[28,0,0,1,0,0,4,4,6],
  #[24,0,0,2,0,0,4,6,10],
  #[23,0,1,0,0,1,6,6,10],
  #[19,0,1,1,0,1,6,6,10],
  #[20,0,0,0,0,2,6,6,10],
  #[16,0,0,1,0,2,6,6,10],
  #[13,0,0,2,0,2,6,3,4],
  #[27,1,1,0,0,0,3,5,8],
  #[27,0,0,0,1,0,5,6,10],
  #[24,1,0,0,0,1,6,6,10],
  #[20,1,0,1,0,1,6,6,10],
  #[18,0,1,0,1,1,6,6,10],
  #[15,1,1,0,0,2,6,6,10],
  #[16,0,0,0,1,2,6,2,2],
  #[28,2,0,0,0,0,2,4,6],
  #[24,2,0,1,0,0,4,5,8],
  #[22,1,1,0,1,0,5,5,8],
  #[23,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 38 45 := by
  apply bounded_of_rows 19 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

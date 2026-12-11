import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,2,2],
  #[24,2,0,0,0,0,2,3,4],
  #[23,1,1,0,0,0,3,4,6],
  #[24,0,0,1,0,0,4,4,6],
  #[20,2,0,1,0,0,4,5,8],
  #[23,0,0,0,1,0,5,4,6],
  #[20,0,0,2,0,0,4,5,8],
  #[18,1,1,0,1,0,5,6,10],
  #[20,1,0,0,0,1,6,6,10],
  #[19,0,1,0,0,1,6,5,8],
  #[18,0,0,0,2,0,5,6,10],
  #[16,1,0,1,0,1,6,6,10],
  #[15,0,1,1,0,1,6,6,10],
  #[15,1,0,0,1,1,6,6,10],
  #[14,0,1,0,1,1,6,6,10],
  #[16,0,0,0,0,2,6,6,10],
  #[12,2,0,0,0,2,6,6,10],
  #[13,1,1,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 36 40 := by
  apply bounded_of_rows 18 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,6,10],
  #[10,0,1,1,0,2,6,6,10],
  #[10,0,1,0,2,1,6,6,10],
  #[11,1,0,1,0,2,6,6,10],
  #[13,0,0,1,0,2,6,6,10],
  #[13,0,0,0,2,1,6,6,10],
  #[12,1,1,0,0,2,6,6,10],
  #[14,0,1,0,0,2,6,6,10],
  #[13,2,0,0,0,2,6,6,10],
  #[15,1,0,0,0,2,6,6,10],
  #[17,0,0,0,0,2,6,6,10],
  #[13,1,1,0,1,1,6,6,10],
  #[15,0,1,0,1,1,6,6,10],
  #[15,0,0,2,0,1,6,6,10],
  #[16,1,0,0,1,1,6,6,10],
  #[18,0,0,0,1,1,6,6,10],
  #[16,0,1,1,0,1,6,5,8],
  #[17,0,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 36 41 := by
  apply bounded_of_rows 18 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,6,10],
  #[14,0,0,1,0,2,6,6,10],
  #[16,1,0,0,0,2,6,6,10],
  #[17,1,0,0,1,1,6,6,10],
  #[20,0,0,1,0,1,6,6,10],
  #[22,1,0,0,0,1,6,5,8],
  #[23,1,0,0,1,0,5,4,6],
  #[26,0,0,1,0,0,4,2,2],
  #[27,1,0,0,0,0,2,6,10],
  #[12,1,0,1,0,2,6,6,10],
  #[14,2,0,0,0,2,6,6,10],
  #[16,0,0,2,0,1,6,6,10],
  #[18,1,0,1,0,1,6,6,10],
  #[20,2,0,0,0,1,6,4,6],
  #[22,0,0,2,0,0,4,4,6],
  #[24,1,0,1,0,0,4,2,2],
  #[25,2,0,0,0,0,2,6,10],
  #[13,0,1,0,2,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 36 42 := by
  apply bounded_of_rows 18 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,6,10],
  #[14,1,1,0,0,2,6,6,10],
  #[18,1,0,0,1,1,6,6,10],
  #[22,0,1,0,0,1,6,5,8],
  #[26,0,0,0,1,0,5,2,2],
  #[26,2,0,0,0,0,2,6,10],
  #[15,0,0,1,0,2,6,6,10],
  #[17,0,1,0,1,1,6,5,8],
  #[21,0,0,0,2,0,5,4,6],
  #[23,0,0,2,0,0,4,3,4],
  #[25,1,1,0,0,0,3,6,10],
  #[12,0,1,0,2,1,6,6,10],
  #[19,0,0,0,0,2,6,6,10],
  #[19,1,0,1,0,1,6,5,8],
  #[21,1,1,0,1,0,5,4,6],
  #[26,0,0,1,0,0,4,6,10],
  #[14,0,0,0,1,2,6,6,10],
  #[16,2,0,0,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 36 43 := by
  apply bounded_of_rows 18 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,4],
  #[26,0,1,0,0,0,3,4,6],
  #[25,0,0,1,0,0,4,4,6],
  #[22,0,1,1,0,0,4,4,6],
  #[21,0,0,2,0,0,4,4,6],
  #[18,0,1,2,0,0,4,4,6],
  #[17,0,0,3,0,0,4,5,8],
  #[17,1,0,0,2,0,5,5,8],
  #[14,1,1,0,2,0,5,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[14,0,0,0,3,0,5,5,8],
  #[11,0,1,0,3,0,5,5,8],
  #[11,0,0,1,3,0,5,1,1],
  #[29,0,0,0,0,0,1,3,4],
  #[26,0,1,0,0,0,3,4,6],
  #[26,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 32 40 := by
  apply bounded_of_rows 16 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[30,0,0,0,0,0,1,1,1],
  #[31,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 32 41 := by
  apply bounded_of_rows 16 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,8],
  #[9,0,0,3,2,0,5,5,8],
  #[10,0,1,2,2,0,5,5,8],
  #[13,0,0,2,2,0,5,5,8],
  #[14,0,1,1,2,0,5,5,8],
  #[17,0,0,1,2,0,5,5,8],
  #[18,0,1,0,2,0,5,5,8],
  #[21,0,0,0,2,0,5,6,10],
  #[21,2,0,0,0,1,6,5,8],
  #[21,1,1,0,1,0,5,5,8],
  #[24,1,0,0,1,0,5,4,6],
  #[23,2,0,1,0,0,4,3,4],
  #[24,2,1,0,0,0,3,2,2],
  #[26,2,0,0,0,0,2,5,8],
  #[11,0,0,0,4,0,5,5,8],
  #[12,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 32 42 := by
  apply bounded_of_rows 16 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,8],
  #[13,0,0,1,3,0,5,6,10],
  #[20,0,0,0,0,2,6,6,10],
  #[19,0,1,1,0,1,6,6,10],
  #[23,0,1,0,0,1,6,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[28,0,0,1,0,0,4,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[13,0,0,1,3,0,5,6,10],
  #[20,0,0,0,0,2,6,6,10],
  #[19,0,1,1,0,1,6,6,10],
  #[23,0,1,0,0,1,6,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[28,0,0,1,0,0,4,1,1],
  #[31,0,0,0,0,0,1,5,8],
  #[15,0,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 32 43 := by
  apply bounded_of_rows 16 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,4,6],
  #[19,2,0,2,0,0,4,4,6],
  #[11,1,1,4,0,0,4,3,4],
  #[28,0,1,0,0,0,3,4,6],
  #[16,2,1,2,0,0,4,4,6],
  #[10,1,0,5,0,0,4,4,6],
  #[27,0,0,1,0,0,4,4,6],
  #[15,2,0,3,0,0,4,4,6],
  #[7,1,1,5,0,0,4,4,6],
  #[24,0,1,1,0,0,4,4,6],
  #[12,2,1,3,0,0,4,4,6],
  #[7,1,0,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 24 40 := by
  apply bounded_of_rows 12 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[22,1,0,2,0,0,4,4,6],
  #[12,2,0,4,0,0,4,4,6],
  #[6,0,1,6,0,0,4,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[14,1,0,4,0,0,4,4,6],
  #[5,2,0,6,0,0,4,5,8],
  #[25,1,0,0,1,0,5,4,6],
  #[16,0,0,4,0,0,4,4,6],
  #[7,1,0,6,0,0,4,5,8],
  #[27,0,0,0,1,0,5,4,6],
  #[14,2,1,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 24 41 := by
  apply bounded_of_rows 12 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[26,1,0,0,1,0,5,4,6],
  #[16,1,1,3,0,0,4,4,6],
  #[11,0,1,5,0,0,4,3,4],
  #[30,0,1,0,0,0,3,4,6],
  #[21,2,0,2,0,0,4,4,6],
  #[15,1,0,4,0,0,4,4,6],
  #[10,0,0,6,0,0,4,4,6],
  #[29,0,0,1,0,0,4,4,6],
  #[18,2,1,2,0,0,4,4,6],
  #[12,1,1,4,0,0,4,4,6],
  #[8,0,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 24 42 := by
  apply bounded_of_rows 12 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[29,0,0,0,1,0,5,4,6],
  #[18,2,0,3,0,0,4,4,6],
  #[14,0,0,5,0,0,4,4,6],
  #[6,1,1,6,0,0,4,4,6],
  #[26,2,0,1,0,0,4,4,6],
  #[22,0,0,3,0,0,4,4,6],
  #[13,1,1,4,0,0,4,4,6],
  #[7,2,0,6,0,0,4,4,6],
  #[30,0,0,1,0,0,4,5,8],
  #[25,0,0,1,1,0,5,4,6],
  #[15,2,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 24 43 := by
  apply bounded_of_rows 12 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w32 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],
  #[4,2,1,3,0,0,4,4,6],
  #[12,0,1,2,0,0,4,4,6],
  #[16,1,0,1,0,0,4,4,6],
  #[3,0,0,5,0,0,4,5,8],
  #[10,0,0,2,1,0,5,5,8],
  #[13,1,1,0,1,0,5,4,6],
  #[18,0,0,1,0,0,4,4,6],
  #[0,2,1,4,0,0,4,5,8],
  #[11,1,0,0,2,0,5,5,8],
  #[15,0,1,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,4,6],
  #[2,1,1,4,0,0,4,5,8],
  #[14,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 28 32 := by
  apply bounded_of_rows 14 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,5,8],
  #[12,1,0,0,2,0,5,5,8],
  #[18,0,0,0,1,0,5,4,6],
  #[2,1,0,5,0,0,4,5,8],
  #[14,0,0,0,2,0,5,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[4,0,0,5,0,0,4,5,8],
  #[12,0,1,1,1,0,5,4,6],
  #[15,2,0,1,0,0,4,4,6],
  #[1,2,1,4,0,0,4,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[17,1,0,1,0,0,4,4,6],
  #[3,1,1,4,0,0,4,5,8],
  #[14,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 28 33 := by
  apply bounded_of_rows 14 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,5,8],
  #[13,0,1,1,1,0,5,3,4],
  #[17,2,1,0,0,0,3,5,8],
  #[10,1,1,0,2,0,5,5,8],
  #[19,0,0,0,1,0,5,5,8],
  #[8,0,1,1,2,0,5,4,6],
  #[14,0,1,2,0,0,4,2,2],
  #[22,1,0,0,0,0,2,5,8],
  #[15,0,0,0,2,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[17,1,0,0,1,0,5,5,8],
  #[10,0,0,0,3,0,5,5,8],
  #[17,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 28 34 := by
  apply bounded_of_rows 14 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[16,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 28 35 := by
  apply bounded_of_rows 14 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

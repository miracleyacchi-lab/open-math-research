import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,5,8],
  #[12,0,1,0,1,0,5,5,8],
  #[7,0,0,1,2,0,5,5,8],
  #[15,0,0,0,1,0,5,5,8],
  #[8,0,1,0,2,0,5,4,6],
  #[14,1,0,1,0,0,4,5,8],
  #[11,0,0,0,2,0,5,3,4],
  #[15,1,1,0,0,0,3,5,8],
  #[10,1,0,1,1,0,5,2,2],
  #[18,1,0,0,0,0,2,5,8],
  #[10,1,1,0,1,0,5,4,6],
  #[2,0,1,4,0,0,4,5,8],
  #[13,1,0,0,1,0,5,5,8],
  #[6,1,1,0,2,0,5,4,6],
  #[13,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 30 30 := by
  apply bounded_of_rows 15 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,5,8],
  #[16,0,0,0,1,0,5,5,8],
  #[12,0,0,0,2,0,5,1,1],
  #[21,0,0,0,0,0,1,5,8],
  #[16,0,0,0,1,0,5,5,8],
  #[12,0,0,0,2,0,5,1,1],
  #[21,0,0,0,0,0,1,5,8],
  #[16,0,0,0,1,0,5,5,8],
  #[12,0,0,0,2,0,5,1,1],
  #[21,0,0,0,0,0,1,5,8],
  #[16,0,0,0,1,0,5,5,8],
  #[12,0,0,0,2,0,5,1,1],
  #[21,0,0,0,0,0,1,5,8],
  #[16,0,0,0,1,0,5,5,8],
  #[13,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 30 31 := by
  apply bounded_of_rows 15 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],
  #[14,2,0,1,0,0,4,5,8],
  #[13,0,0,1,1,0,5,5,8],
  #[8,1,1,0,2,0,5,2,2],
  #[20,1,0,0,0,0,2,4,6],
  #[15,0,1,1,0,0,4,5,8],
  #[11,1,0,1,1,0,5,5,8],
  #[7,0,1,2,1,0,5,2,2],
  #[18,2,0,0,0,0,2,5,8],
  #[17,0,0,0,1,0,5,4,6],
  #[10,0,0,3,0,0,4,5,8],
  #[9,0,0,1,2,0,5,3,4],
  #[19,0,1,0,0,0,3,5,8],
  #[15,1,0,0,1,0,5,5,8],
  #[11,0,1,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 30 32 := by
  apply bounded_of_rows 15 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,3,4],
  #[16,2,1,0,0,0,3,5,8],
  #[18,0,0,0,1,0,5,4,6],
  #[12,0,1,2,0,0,4,5,8],
  #[13,0,0,0,2,0,5,5,8],
  #[7,0,1,2,1,0,5,5,8],
  #[9,0,0,0,3,0,5,3,4],
  #[20,0,1,0,0,0,3,4,6],
  #[15,2,0,1,0,0,4,5,8],
  #[15,0,1,0,1,0,5,4,6],
  #[11,0,0,3,0,0,4,5,8],
  #[10,0,1,0,2,0,5,5,8],
  #[7,0,0,3,1,0,5,2,2],
  #[21,1,0,0,0,0,2,4,6],
  #[20,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 30 33 := by
  apply bounded_of_rows 15 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

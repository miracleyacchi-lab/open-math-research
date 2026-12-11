import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w32 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,5,8],
  #[7,1,1,0,2,0,5,5,8],
  #[11,1,0,1,1,0,5,5,8],
  #[17,0,0,0,1,0,5,3,4],
  #[18,0,1,0,0,0,3,5,8],
  #[6,1,0,1,2,0,5,5,8],
  #[12,0,0,0,2,0,5,5,8],
  #[14,0,1,0,1,0,5,4,6],
  #[17,0,0,1,0,0,4,5,8],
  #[7,0,0,0,3,0,5,5,8],
  #[9,0,1,0,2,0,5,5,8],
  #[13,0,0,1,1,0,5,4,6],
  #[15,0,1,1,0,0,4,2,2],
  #[17,2,0,0,0,0,2,5,8],
  #[8,0,0,1,2,0,5,5,8],
  #[11,0,1,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 32 32 := by
  apply bounded_of_rows 16 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,5,8],
  #[10,0,0,2,1,0,5,4,6],
  #[15,0,0,2,0,0,4,2,2],
  #[18,2,0,0,0,0,2,5,8],
  #[8,1,1,0,2,0,5,5,8],
  #[13,1,1,0,1,0,5,3,4],
  #[17,1,1,0,0,0,3,5,8],
  #[9,0,0,1,2,0,5,5,8],
  #[14,0,0,1,1,0,5,4,6],
  #[18,0,0,1,0,0,4,5,8],
  #[6,0,0,3,1,0,5,4,6],
  #[11,0,0,3,0,0,4,4,6],
  #[14,2,0,1,0,0,4,5,8],
  #[8,0,0,0,3,0,5,5,8],
  #[13,0,0,0,2,0,5,5,8],
  #[18,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 32 33 := by
  apply bounded_of_rows 16 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,5,8],
  #[12,0,1,1,1,0,5,3,4],
  #[16,2,1,0,0,0,3,5,8],
  #[9,1,1,0,2,0,5,5,8],
  #[18,0,0,0,1,0,5,5,8],
  #[7,0,1,1,2,0,5,4,6],
  #[13,0,1,2,0,0,4,2,2],
  #[21,1,0,0,0,0,2,5,8],
  #[14,0,0,0,2,0,5,4,6],
  #[19,0,0,1,0,0,4,5,8],
  #[8,0,1,2,1,0,5,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[9,0,0,0,3,0,5,5,8],
  #[15,0,0,1,1,0,5,2,2],
  #[19,2,0,0,0,0,2,5,8],
  #[13,1,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 32 34 := by
  apply bounded_of_rows 16 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1],
  #[24,0,0,0,0,0,1,5,8],
  #[14,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 32 35 := by
  apply bounded_of_rows 16 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

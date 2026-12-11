import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],
  #[15,1,1,0,1,0,5,5,8],
  #[9,0,0,3,1,0,5,4,6],
  #[19,1,0,1,0,0,4,5,8],
  #[14,1,0,0,2,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,1,0,1,0,5,5,8],
  #[9,0,0,3,1,0,5,4,6],
  #[19,1,0,1,0,0,4,5,8],
  #[14,1,0,0,2,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,1,0,1,0,5,5,8],
  #[9,0,0,3,1,0,5,4,6],
  #[19,1,0,1,0,0,4,5,8],
  #[14,1,0,0,2,0,5,1,1],
  #[26,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 32 36 := by
  apply bounded_of_rows 16 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,5,8],
  #[19,1,0,0,1,0,5,5,8],
  #[13,0,0,2,1,0,5,5,8],
  #[9,0,1,0,3,0,5,4,6],
  #[18,2,0,1,0,0,4,5,8],
  #[14,0,1,1,1,0,5,5,8],
  #[12,0,0,0,3,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[17,0,0,1,1,0,5,5,8],
  #[11,1,0,1,2,0,5,2,2],
  #[22,2,0,0,0,0,2,5,8],
  #[18,0,1,0,1,0,5,5,8],
  #[11,1,1,0,2,0,5,5,8],
  #[6,0,1,2,2,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[16,1,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 32 37 := by
  apply bounded_of_rows 16 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[15,0,0,3,0,0,4,5,8],
  #[11,1,0,1,2,0,5,5,8],
  #[9,0,0,1,3,0,5,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[16,1,0,1,1,0,5,5,8],
  #[13,0,0,1,2,0,5,5,8],
  #[7,0,1,2,2,0,5,4,6],
  #[21,1,0,1,0,0,4,5,8],
  #[18,0,0,1,1,0,5,5,8],
  #[11,0,1,2,1,0,5,5,8],
  #[8,1,1,0,3,0,5,4,6],
  #[23,0,0,1,0,0,4,4,6],
  #[16,0,1,2,0,0,4,5,8],
  #[13,1,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 32 38 := by
  apply bounded_of_rows 16 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[24,0,0,1,0,0,4,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[13,1,1,0,2,0,5,5,8],
  #[13,0,0,0,3,0,5,5,8],
  #[10,0,0,1,3,0,5,3,4],
  #[23,1,1,0,0,0,3,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[19,0,0,1,1,0,5,5,8],
  #[15,0,0,2,1,0,5,5,8],
  #[11,0,0,3,1,0,5,5,8],
  #[9,1,1,0,3,0,5,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[20,2,0,1,0,0,4,5,8],
  #[19,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 32 39 := by
  apply bounded_of_rows 16 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

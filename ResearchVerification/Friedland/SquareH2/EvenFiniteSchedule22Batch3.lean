import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[24,0,0,1,0,0,4,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[12,0,0,4,0,0,4,4,6],
  #[9,0,0,5,0,0,4,2,2],
  #[26,1,0,0,0,0,2,4,6],
  #[22,1,0,1,0,0,4,4,6],
  #[18,1,0,2,0,0,4,4,6],
  #[14,1,0,3,0,0,4,4,6],
  #[11,1,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 22 36 := by
  apply bounded_of_rows 11 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,4],
  #[24,1,1,0,0,0,3,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[21,0,0,2,0,0,4,4,6],
  #[16,1,1,2,0,0,4,4,6],
  #[13,2,0,3,0,0,4,4,6],
  #[13,0,0,4,0,0,4,4,6],
  #[8,1,1,4,0,0,4,4,6],
  #[6,2,0,5,0,0,4,1,1],
  #[29,0,0,0,0,0,1,3,4],
  #[25,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 22 37 := by
  apply bounded_of_rows 11 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,4],
  #[27,0,1,0,0,0,3,4,6],
  #[26,0,0,1,0,0,4,4,6],
  #[23,0,1,1,0,0,4,4,6],
  #[22,0,0,2,0,0,4,4,6],
  #[19,0,1,2,0,0,4,4,6],
  #[18,0,0,3,0,0,4,4,6],
  #[15,0,1,3,0,0,4,4,6],
  #[14,0,0,4,0,0,4,4,6],
  #[11,0,1,4,0,0,4,4,6],
  #[11,0,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 22 38 := by
  apply bounded_of_rows 11 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,2],
  #[29,1,0,0,0,0,2,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[28,0,1,0,0,0,3,3,4],
  #[26,1,1,0,0,0,3,3,4],
  #[24,2,1,0,0,0,3,4,6],
  #[27,0,0,1,0,0,4,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[23,2,0,1,0,0,4,4,6],
  #[24,0,1,1,0,0,4,4,6],
  #[23,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 22 39 := by
  apply bounded_of_rows 11 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

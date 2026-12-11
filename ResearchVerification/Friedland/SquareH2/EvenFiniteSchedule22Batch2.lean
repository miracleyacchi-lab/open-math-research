import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w32 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,4,6],
  #[13,2,1,1,0,0,4,4,6],
  #[8,1,1,3,0,0,4,2,2],
  #[20,2,0,0,0,0,2,4,6],
  #[14,1,0,2,0,0,4,4,6],
  #[9,0,0,4,0,0,4,3,4],
  #[19,1,1,0,0,0,3,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[5,2,0,4,0,0,4,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[11,2,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 22 32 := by
  apply bounded_of_rows 11 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,4,6],
  #[16,1,1,1,0,0,4,4,6],
  #[9,2,0,3,0,0,4,4,6],
  #[6,0,0,5,0,0,4,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[13,0,0,3,0,0,4,4,6],
  #[5,1,1,4,0,0,4,4,6],
  #[21,0,0,1,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[6,2,0,4,0,0,4,3,4],
  #[21,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 22 33 := by
  apply bounded_of_rows 11 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[19,0,1,1,0,0,4,4,6],
  #[14,0,0,3,0,0,4,4,6],
  #[8,0,1,4,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[18,0,0,2,0,0,4,4,6],
  #[11,0,1,3,0,0,4,4,6],
  #[7,0,0,5,0,0,4,4,6],
  #[22,0,0,1,0,0,4,4,6],
  #[15,0,1,2,0,0,4,4,6],
  #[11,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 22 34 := by
  apply bounded_of_rows 11 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[21,1,0,1,0,0,4,4,6],
  #[15,2,0,2,0,0,4,4,6],
  #[12,0,1,3,0,0,4,4,6],
  #[7,1,1,4,0,0,4,2,2],
  #[25,1,0,0,0,0,2,4,6],
  #[19,2,0,1,0,0,4,4,6],
  #[16,0,1,2,0,0,4,4,6],
  #[10,1,1,3,0,0,4,4,6],
  #[5,2,1,4,0,0,4,2,2],
  #[24,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 22 35 := by
  apply bounded_of_rows 11 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

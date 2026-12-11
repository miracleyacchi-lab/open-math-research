import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],
  #[13,0,0,2,0,0,4,4,6],
  #[6,0,0,4,0,0,4,4,6],
  #[15,1,0,1,0,0,4,4,6],
  #[8,1,0,3,0,0,4,2,2],
  #[17,2,0,0,0,0,2,4,6],
  #[9,2,0,2,0,0,4,4,6],
  #[2,2,0,4,0,0,4,4,6],
  #[14,0,1,1,0,0,4,4,6],
  #[7,0,1,3,0,0,4,3,4],
  #[16,1,1,0,0,0,3,4,6],
  #[8,1,1,2,0,0,4,4,6],
  #[2,1,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 26 30 := by
  apply bounded_of_rows 13 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[7,2,0,3,0,0,4,1,1],
  #[22,0,0,0,0,0,1,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[7,2,0,3,0,0,4,1,1],
  #[22,0,0,0,0,0,1,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[7,2,0,3,0,0,4,1,1],
  #[22,0,0,0,0,0,1,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[7,2,0,3,0,0,4,1,1],
  #[23,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 26 31 := by
  apply bounded_of_rows 13 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,6],
  #[15,2,0,1,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[8,0,0,4,0,0,4,2,2],
  #[21,1,0,0,0,0,2,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[8,2,1,2,0,0,4,4,6],
  #[6,1,0,4,0,0,4,2,2],
  #[19,2,0,0,0,0,2,4,6],
  #[14,1,1,1,0,0,4,4,6],
  #[11,0,0,3,0,0,4,4,6],
  #[4,2,0,4,0,0,4,3,4],
  #[21,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 26 32 := by
  apply bounded_of_rows 13 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[16,0,0,2,0,0,4,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[8,0,0,4,0,0,4,4,6],
  #[5,0,0,5,0,0,4,3,4],
  #[19,1,1,0,0,0,3,4,6],
  #[15,1,1,1,0,0,4,4,6],
  #[11,1,1,2,0,0,4,4,6],
  #[7,1,1,3,0,0,4,4,6],
  #[4,1,1,4,0,0,4,2,2],
  #[20,2,0,0,0,0,2,4,6],
  #[17,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 26 33 := by
  apply bounded_of_rows 13 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

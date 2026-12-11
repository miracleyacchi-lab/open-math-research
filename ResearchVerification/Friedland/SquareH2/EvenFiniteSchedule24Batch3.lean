import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[12,2,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[10,1,0,4,0,0,4,4,6],
  #[18,1,1,1,0,0,4,4,6],
  #[8,0,0,5,0,0,4,4,6],
  #[17,0,1,2,0,0,4,1,1],
  #[27,0,0,0,0,0,1,4,6],
  #[12,2,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[10,1,0,4,0,0,4,4,6],
  #[19,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 24 36 := by
  apply bounded_of_rows 12 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[18,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 24 37 := by
  apply bounded_of_rows 12 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[14,2,1,2,0,0,4,4,6],
  #[5,1,1,5,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[8,1,0,5,0,0,4,4,6],
  #[18,2,1,1,0,0,4,4,6],
  #[9,1,1,4,0,0,4,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[12,1,0,4,0,0,4,3,4],
  #[22,2,1,0,0,0,3,4,6],
  #[13,1,1,3,0,0,4,2,2],
  #[26,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 24 38 := by
  apply bounded_of_rows 12 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,4,6],
  #[19,0,1,2,0,0,4,4,6],
  #[11,0,0,5,0,0,4,4,6],
  #[24,1,0,1,0,0,4,4,6],
  #[13,1,1,3,0,0,4,4,6],
  #[5,1,0,6,0,0,4,4,6],
  #[18,2,0,2,0,0,4,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[26,0,0,1,0,0,4,4,6],
  #[15,0,1,3,0,0,4,4,6],
  #[7,0,0,6,0,0,4,4,6],
  #[22,1,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 24 39 := by
  apply bounded_of_rows 12 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

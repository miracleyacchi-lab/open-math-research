import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w32 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,6],
  #[6,1,0,4,0,0,4,4,6],
  #[10,1,0,3,0,0,4,4,6],
  #[14,1,0,2,0,0,4,4,6],
  #[18,1,0,1,0,0,4,2,2],
  #[21,1,0,0,0,0,2,4,6],
  #[4,2,0,4,0,0,4,4,6],
  #[8,2,0,3,0,0,4,4,6],
  #[12,2,0,2,0,0,4,4,6],
  #[16,2,0,1,0,0,4,2,2],
  #[19,2,0,0,0,0,2,4,6],
  #[6,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 24 32 := by
  apply bounded_of_rows 12 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1],
  #[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1],
  #[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 24 33 := by
  apply bounded_of_rows 12 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[16,2,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 24 34 := by
  apply bounded_of_rows 12 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[12,0,1,3,0,0,4,4,6],
  #[18,2,0,1,0,0,4,4,6],
  #[4,2,1,4,0,0,4,4,6],
  #[14,1,1,2,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[11,0,0,4,0,0,4,4,6],
  #[15,2,1,1,0,0,4,4,6],
  #[3,2,0,5,0,0,4,4,6],
  #[13,1,0,3,0,0,4,4,6],
  #[22,0,0,1,0,0,4,4,6],
  #[9,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 24 35 := by
  apply bounded_of_rows 12 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

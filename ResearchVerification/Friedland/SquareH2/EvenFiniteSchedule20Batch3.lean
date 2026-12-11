import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w35 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,3,4],
  #[0,1,9,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,3,4],
  #[0,1,9,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,4,6],
  #[7,1,1,4,0,0,4,3,4],
  #[5,1,7,0,0,0,3,3,4],
  #[11,1,5,0,0,0,3,2,2],
  #[8,10,0,0,0,0,2,2,2],
  #[20,4,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 20 35 := by
  apply bounded_of_rows 10 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[8,1,1,4,0,0,4,4,6],
  #[14,0,1,3,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[23,1,0,1,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[8,1,1,4,0,0,4,4,6],
  #[14,0,1,3,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[23,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 20 36 := by
  apply bounded_of_rows 10 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[11,0,1,4,0,0,4,4,6],
  #[18,0,0,3,0,0,4,4,6],
  #[23,0,1,1,0,0,4,1,1],
  #[29,0,0,0,0,0,1,4,6],
  #[11,0,1,4,0,0,4,4,6],
  #[18,0,0,3,0,0,4,4,6],
  #[23,0,1,1,0,0,4,1,1],
  #[29,0,0,0,0,0,1,4,6],
  #[12,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 20 37 := by
  apply bounded_of_rows 10 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,4,6],
  #[12,2,0,4,0,0,4,4,6],
  #[20,2,0,2,0,0,4,2,2],
  #[27,2,0,0,0,0,2,4,6],
  #[11,1,1,4,0,0,4,4,6],
  #[19,1,1,2,0,0,4,3,4],
  #[26,1,1,0,0,0,3,4,6],
  #[12,0,0,5,0,0,4,4,6],
  #[20,0,0,3,0,0,4,4,6],
  #[28,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 20 39 := by
  apply bounded_of_rows 10 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

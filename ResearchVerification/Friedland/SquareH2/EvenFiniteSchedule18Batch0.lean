import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w18 : Array (Array ℕ) := #[#[12,0,0,0,0,0,1,3,4],
  #[5,1,2,0,0,0,3,1,1],
  #[12,0,0,0,0,0,1,3,4],
  #[5,1,2,0,0,0,3,1,1],
  #[12,0,0,0,0,0,1,3,4],
  #[5,1,2,0,0,0,3,1,1],
  #[12,0,0,0,0,0,1,3,4],
  #[5,1,2,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_18 : BoundedSquare 18 18 := by
  apply bounded_of_rows 9 18 w18
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w19 : Array (Array ℕ) := #[#[13,0,0,0,0,0,1,3,4],
  #[7,0,2,0,0,0,3,3,4],
  #[2,0,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,3,4],
  #[7,0,2,0,0,0,3,3,4],
  #[2,0,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,3,4],
  #[7,0,2,0,0,0,3,3,4],
  #[3,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_19 : BoundedSquare 18 19 := by
  apply bounded_of_rows 9 19 w19
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w20 : Array (Array ℕ) := #[#[14,0,0,0,0,0,1,2,2],
  #[4,5,0,0,0,0,2,3,4],
  #[3,1,3,0,0,0,3,3,4],
  #[0,0,5,0,0,0,3,2,2],
  #[12,1,0,0,0,0,2,2,2],
  #[2,6,0,0,0,0,2,3,4],
  #[2,2,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,2,2],
  #[5,5,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_20 : BoundedSquare 18 20 := by
  apply bounded_of_rows 9 20 w20
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w22 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,2,2],
  #[12,2,0,0,0,0,2,3,4],
  #[11,1,1,0,0,0,3,3,4],
  #[10,0,2,0,0,0,3,3,4],
  #[6,2,2,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,3,4],
  #[4,0,4,0,0,0,3,3,4],
  #[0,2,4,0,0,0,3,3,4],
  #[1,1,5,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 18 22 := by
  apply bounded_of_rows 9 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

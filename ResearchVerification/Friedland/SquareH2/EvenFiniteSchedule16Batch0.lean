import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w16 : Array (Array ℕ) := #[#[11,0,0,0,0,0,1,2,2],
  #[9,1,0,0,0,0,2,2,2],
  #[7,2,0,0,0,0,2,2,2],
  #[5,3,0,0,0,0,2,2,2],
  #[3,4,0,0,0,0,2,2,2],
  #[1,5,0,0,0,0,2,2,2],
  #[0,6,0,0,0,0,2,1,1],
  #[12,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_16 : BoundedSquare 16 16 := by
  apply bounded_of_rows 8 16 w16
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w17 : Array (Array ℕ) := #[#[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_17 : BoundedSquare 16 17 := by
  apply bounded_of_rows 8 17 w17
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w18 : Array (Array ℕ) := #[#[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_18 : BoundedSquare 16 18 := by
  apply bounded_of_rows 8 18 w18
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w19 : Array (Array ℕ) := #[#[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_19 : BoundedSquare 16 19 := by
  apply bounded_of_rows 8 19 w19
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

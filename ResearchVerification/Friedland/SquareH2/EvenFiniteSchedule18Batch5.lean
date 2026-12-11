import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w51 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,3,4],
  #[39,1,1,0,0,0,3,4,6],
  #[36,2,0,1,0,0,4,4,6],
  #[36,0,0,2,0,0,4,4,6],
  #[31,1,1,2,0,0,4,4,6],
  #[28,2,0,3,0,0,4,4,6],
  #[28,0,0,4,0,0,4,4,6],
  #[23,1,1,4,0,0,4,4,6],
  #[21,2,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 18 51 := by
  apply bounded_of_rows 9 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w56 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 18 56 := by
  apply bounded_of_rows 9 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,4,6],
  #[12,1,0,9,0,0,4,4,6],
  #[14,0,0,9,0,0,4,4,6],
  #[11,2,1,8,0,0,4,4,6],
  #[13,1,1,8,0,0,4,4,6],
  #[15,0,1,8,0,0,4,4,6],
  #[14,2,0,8,0,0,4,4,6],
  #[16,1,0,8,0,0,4,4,6],
  #[19,0,0,8,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 18 57 := by
  apply bounded_of_rows 9 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w64 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,6],
  #[17,2,0,9,0,0,4,4,6],
  #[23,1,0,8,0,0,4,4,6],
  #[29,0,0,7,0,0,4,4,6],
  #[30,2,1,5,0,0,4,4,6],
  #[36,1,1,4,0,0,4,4,6],
  #[42,0,1,3,0,0,4,4,6],
  #[45,2,0,2,0,0,4,4,6],
  #[51,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_64 : BoundedSquare 18 64 := by
  apply bounded_of_rows 9 64 w64
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 22 40 := by
  apply bounded_of_rows 11 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[5,2,0,6,0,0,4,4,6],
  #[9,0,0,6,0,0,4,4,6],
  #[8,1,1,5,0,0,4,4,6],
  #[9,2,0,5,0,0,4,4,6],
  #[13,0,0,5,0,0,4,4,6],
  #[12,1,1,4,0,0,4,4,6],
  #[13,2,0,4,0,0,4,4,6],
  #[17,0,0,4,0,0,4,4,6],
  #[16,1,1,3,0,0,4,4,6],
  #[18,2,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 22 41 := by
  apply bounded_of_rows 11 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,6],
  #[8,1,0,6,0,0,4,4,6],
  #[11,0,1,5,0,0,4,4,6],
  #[11,2,1,4,0,0,4,4,6],
  #[16,1,0,4,0,0,4,4,6],
  #[19,0,1,3,0,0,4,4,6],
  #[19,2,1,2,0,0,4,4,6],
  #[24,1,0,2,0,0,4,4,6],
  #[27,0,1,1,0,0,4,3,4],
  #[27,2,1,0,0,0,3,2,2],
  #[33,1,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 22 42 := by
  apply bounded_of_rows 11 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,6],
  #[9,1,0,6,0,0,4,4,6],
  #[11,2,0,5,0,0,4,4,6],
  #[16,0,1,4,0,0,4,4,6],
  #[18,1,1,3,0,0,4,4,6],
  #[20,2,1,2,0,0,4,4,6],
  #[27,0,0,2,0,0,4,4,6],
  #[29,1,0,1,0,0,4,2,2],
  #[30,2,0,0,0,0,2,4,6],
  #[8,0,1,6,0,0,4,4,6],
  #[11,1,1,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 22 43 := by
  apply bounded_of_rows 11 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

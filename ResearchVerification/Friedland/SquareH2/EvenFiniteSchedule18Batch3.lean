import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w35 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,3,4],
  #[12,1,5,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,3,4],
  #[12,1,5,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,3,4],
  #[12,1,5,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,3,4],
  #[12,1,5,0,0,0,3,1,1],
  #[29,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 18 35 := by
  apply bounded_of_rows 9 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,2,2],
  #[0,15,0,0,0,0,2,3,4],
  #[1,0,10,0,0,0,3,2,2],
  #[12,9,0,0,0,0,2,3,4],
  #[7,0,8,0,0,0,3,2,2],
  #[24,3,0,0,0,0,2,3,4],
  #[13,0,6,0,0,0,3,1,1],
  #[30,0,0,0,0,0,1,2,2],
  #[1,15,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 18 37 := by
  apply bounded_of_rows 9 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,2],
  #[3,14,0,0,0,0,2,3,4],
  #[3,1,9,0,0,0,3,2,2],
  #[21,5,0,0,0,0,2,3,4],
  #[12,1,6,0,0,0,3,1,1],
  #[31,0,0,0,0,0,1,2,2],
  #[3,14,0,0,0,0,2,3,4],
  #[3,1,9,0,0,0,3,2,2],
  #[22,5,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 18 38 := by
  apply bounded_of_rows 9 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,6],
  #[23,1,0,2,0,0,4,3,4],
  #[6,2,8,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,4,6],
  #[23,1,0,2,0,0,4,3,4],
  #[6,2,8,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,4,6],
  #[23,1,0,2,0,0,4,3,4],
  #[6,2,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 18 40 := by
  apply bounded_of_rows 9 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

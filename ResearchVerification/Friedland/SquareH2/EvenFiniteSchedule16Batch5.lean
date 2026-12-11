import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w59 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,3,4],
  #[9,1,14,0,0,0,3,3,4],
  #[24,1,9,0,0,0,3,2,2],
  #[27,13,0,0,0,0,2,1,1],
  #[52,0,0,0,0,0,1,3,4],
  #[9,1,14,0,0,0,3,3,4],
  #[24,1,9,0,0,0,3,2,2],
  #[27,13,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 16 59 := by
  apply bounded_of_rows 8 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w60 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,3,4],
  #[10,1,14,0,0,0,3,3,4],
  #[27,0,9,0,0,0,3,3,4],
  #[40,2,3,0,0,0,3,3,4],
  #[0,0,18,0,0,0,3,3,4],
  #[14,2,12,0,0,0,3,3,4],
  #[31,1,7,0,0,0,3,4,6],
  #[50,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_60 : BoundedSquare 16 60 := by
  apply bounded_of_rows 8 60 w60
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w72 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,3,4],
  #[20,2,14,0,0,0,3,4,6],
  #[50,2,1,2,0,0,4,3,4],
  #[4,1,20,0,0,0,3,3,4],
  #[31,1,11,0,0,0,3,4,6],
  #[59,1,0,1,0,0,4,3,4],
  #[15,0,17,0,0,0,3,4,6],
  #[50,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_72 : BoundedSquare 16 72 := by
  apply bounded_of_rows 8 72 w72
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w73 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,4],
  #[21,2,14,0,0,0,3,4,6],
  #[53,1,1,2,0,0,4,3,4],
  #[7,0,20,0,0,0,3,3,4],
  #[33,2,10,0,0,0,3,3,4],
  #[61,1,1,0,0,0,3,3,4],
  #[19,0,16,0,0,0,3,4,6],
  #[51,2,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_73 : BoundedSquare 16 73 := by
  apply bounded_of_rows 8 73 w73
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

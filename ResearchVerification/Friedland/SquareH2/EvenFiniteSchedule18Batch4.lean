import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w41 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,2,2],
  #[10,12,0,0,0,0,2,3,4],
  #[11,0,8,0,0,0,3,1,1],
  #[34,0,0,0,0,0,1,2,2],
  #[10,12,0,0,0,0,2,3,4],
  #[11,0,8,0,0,0,3,1,1],
  #[34,0,0,0,0,0,1,2,2],
  #[10,12,0,0,0,0,2,3,4],
  #[11,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 18 41 := by
  apply bounded_of_rows 9 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],
  #[31,0,1,1,0,0,4,4,6],
  #[26,0,0,3,0,0,4,4,6],
  #[19,0,1,4,0,0,4,3,4],
  #[3,0,12,0,0,0,3,2,2],
  #[36,1,0,0,0,0,2,4,6],
  #[29,1,1,1,0,0,4,4,6],
  #[24,1,0,3,0,0,4,4,6],
  #[18,1,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 18 45 := by
  apply bounded_of_rows 9 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,2,2],
  #[23,8,0,0,0,0,2,2,2],
  #[7,16,0,0,0,0,2,3,4],
  #[15,0,8,0,0,0,3,3,4],
  #[6,2,10,0,0,0,3,1,1],
  #[39,0,0,0,0,0,1,2,2],
  #[23,8,0,0,0,0,2,2,2],
  #[7,16,0,0,0,0,2,3,4],
  #[16,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 18 46 := by
  apply bounded_of_rows 9 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,4],
  #[36,2,1,0,0,0,3,4,6],
  #[34,1,1,1,0,0,4,4,6],
  #[32,0,1,2,0,0,4,4,6],
  #[27,2,0,3,0,0,4,4,6],
  #[25,1,0,4,0,0,4,4,6],
  #[23,0,0,5,0,0,4,4,6],
  #[16,2,1,5,0,0,4,4,6],
  #[15,1,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 18 50 := by
  apply bounded_of_rows 9 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

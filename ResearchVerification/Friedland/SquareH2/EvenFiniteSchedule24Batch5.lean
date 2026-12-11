import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w44 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,6],
  #[27,2,0,1,0,0,4,5,8],
  #[26,0,0,1,1,0,5,4,6],
  #[19,0,0,4,0,0,4,4,6],
  #[11,2,0,5,0,0,4,4,6],
  #[7,1,1,6,0,0,4,3,4],
  #[28,2,1,0,0,0,3,5,8],
  #[27,0,1,0,1,0,5,5,8],
  #[23,1,0,0,2,0,5,4,6],
  #[12,2,1,4,0,0,4,4,6],
  #[10,1,0,6,0,0,4,2,2],
  #[32,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 24 44 := by
  apply bounded_of_rows 12 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,4,6],
  #[30,1,0,1,0,0,4,5,8],
  #[26,1,1,0,1,0,5,5,8],
  #[24,1,0,0,2,0,5,4,6],
  #[15,1,1,4,0,0,4,4,6],
  #[9,2,1,5,0,0,4,4,6],
  #[9,0,0,7,0,0,4,3,4],
  #[29,2,1,0,0,0,3,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[24,0,1,1,1,0,5,5,8],
  #[22,0,0,1,2,0,5,4,6],
  #[14,0,1,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 24 45 := by
  apply bounded_of_rows 12 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,3,4],
  #[30,2,1,0,0,0,3,5,8],
  #[32,0,0,0,1,0,5,4,6],
  #[26,0,1,2,0,0,4,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[21,0,1,2,1,0,5,5,8],
  #[22,0,0,0,3,0,5,4,6],
  #[10,2,1,5,0,0,4,4,6],
  #[9,1,1,6,0,0,4,1,1],
  #[37,0,0,0,0,0,1,3,4],
  #[30,2,1,0,0,0,3,5,8],
  #[33,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 24 46 := by
  apply bounded_of_rows 12 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,3,4],
  #[35,0,1,0,0,0,3,4,6],
  #[34,0,0,1,0,0,4,4,6],
  #[31,0,1,1,0,0,4,4,6],
  #[30,0,0,2,0,0,4,4,6],
  #[27,0,1,2,0,0,4,4,6],
  #[26,0,0,3,0,0,4,5,8],
  #[26,1,0,0,2,0,5,5,8],
  #[23,1,1,0,2,0,5,5,8],
  #[22,1,0,1,2,0,5,5,8],
  #[23,0,0,0,3,0,5,5,8],
  #[22,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 24 47 := by
  apply bounded_of_rows 12 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w44 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,8],
  #[13,1,1,0,3,0,5,6,10],
  #[22,0,0,0,1,1,6,6,10],
  #[25,1,0,0,0,1,6,4,6],
  #[26,1,0,1,0,0,4,5,8],
  #[11,1,0,0,4,0,5,6,10],
  #[17,2,0,0,0,2,6,5,8],
  #[20,0,1,0,2,0,5,5,8],
  #[23,1,1,0,1,0,5,3,4],
  #[25,2,1,0,0,0,3,5,8],
  #[11,0,1,1,3,0,5,6,10],
  #[21,0,0,0,0,2,6,6,10],
  #[23,0,0,1,0,1,6,4,6],
  #[25,0,0,2,0,0,4,3,4],
  #[29,0,1,0,0,0,3,5,8],
  #[14,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 32 44 := by
  apply bounded_of_rows 16 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[16,0,1,0,3,0,5,6,10],
  #[22,1,0,1,0,1,6,5,8],
  #[27,1,0,0,1,0,5,1,1],
  #[33,0,0,0,0,0,1,5,8],
  #[16,0,1,0,3,0,5,6,10],
  #[22,1,0,1,0,1,6,5,8],
  #[27,1,0,0,1,0,5,1,1],
  #[33,0,0,0,0,0,1,5,8],
  #[16,0,1,0,3,0,5,6,10],
  #[22,1,0,1,0,1,6,5,8],
  #[27,1,0,0,1,0,5,1,1],
  #[33,0,0,0,0,0,1,5,8],
  #[16,0,1,0,3,0,5,6,10],
  #[22,1,0,1,0,1,6,5,8],
  #[27,1,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 32 45 := by
  apply bounded_of_rows 16 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[29,0,0,0,0,1,6,1,1],
  #[34,0,0,0,0,0,1,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[29,0,0,0,0,1,6,1,1],
  #[34,0,0,0,0,0,1,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[29,0,0,0,0,1,6,1,1],
  #[34,0,0,0,0,0,1,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[29,0,0,0,0,1,6,1,1],
  #[34,0,0,0,0,0,1,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[29,0,0,0,0,1,6,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 32 46 := by
  apply bounded_of_rows 16 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,10],
  #[22,0,1,0,1,1,6,5,8],
  #[30,0,0,0,1,0,5,6,10],
  #[17,0,1,0,2,1,6,5,8],
  #[26,0,0,0,2,0,5,2,2],
  #[31,2,0,0,0,0,2,6,10],
  #[24,0,0,0,0,2,6,4,6],
  #[27,0,0,2,0,0,4,6,10],
  #[19,0,0,0,1,2,6,6,10],
  #[24,1,0,1,0,1,6,3,4],
  #[30,1,1,0,0,0,3,6,10],
  #[20,2,0,0,0,2,6,5,8],
  #[25,1,1,0,1,0,5,6,10],
  #[16,0,0,2,0,2,6,6,10],
  #[23,0,1,1,0,1,6,4,6],
  #[33,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 32 47 := by
  apply bounded_of_rows 16 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32

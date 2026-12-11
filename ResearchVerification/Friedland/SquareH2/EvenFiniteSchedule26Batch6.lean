import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,4,6],
  #[29,0,1,2,0,0,4,5,8],
  #[25,0,0,0,3,0,5,5,8],
  #[15,0,1,2,3,0,5,5,8],
  #[33,1,0,0,1,0,5,5,8],
  #[26,0,0,1,2,0,5,5,8],
  #[19,1,0,0,4,0,5,4,6],
  #[34,1,0,1,0,0,4,5,8],
  #[27,0,0,2,1,0,5,5,8],
  #[20,1,0,1,3,0,5,3,4],
  #[37,0,1,0,0,0,3,4,6],
  #[28,0,0,3,0,0,4,5,8],
  #[24,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 26 50 := by
  apply bounded_of_rows 13 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],
  #[31,1,1,0,1,0,5,5,8],
  #[24,0,0,3,1,0,5,5,8],
  #[19,0,0,2,3,0,5,4,6],
  #[37,0,0,1,0,0,4,5,8],
  #[31,0,0,0,2,0,5,5,8],
  #[21,1,1,0,3,0,5,5,8],
  #[15,0,0,3,3,0,5,4,6],
  #[33,0,0,2,0,0,4,5,8],
  #[27,0,0,1,2,0,5,5,8],
  #[22,0,0,0,4,0,5,3,4],
  #[36,1,1,0,0,0,3,4,6],
  #[30,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 26 51 := by
  apply bounded_of_rows 13 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26

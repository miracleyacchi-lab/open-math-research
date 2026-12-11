import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w58 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,10],
  #[28,1,0,0,1,2,6,6,10],
  #[36,0,0,0,1,1,6,4,6],
  #[39,0,1,1,0,0,4,6,10],
  #[25,0,0,0,2,2,6,6,10],
  #[30,1,1,0,0,2,6,6,10],
  #[38,0,1,0,0,1,6,2,2],
  #[42,2,0,0,0,0,2,6,10],
  #[27,0,1,0,1,2,6,6,10],
  #[33,0,0,2,0,1,6,5,8],
  #[39,1,0,0,1,0,5,6,10],
  #[23,1,0,1,0,3,6,6,10],
  #[31,0,0,1,0,2,6,5,8],
  #[37,0,0,0,2,0,5,3,4],
  #[42,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 30 58 := by
  apply bounded_of_rows 15 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,6,10],
  #[29,0,1,1,0,2,6,5,8],
  #[38,0,0,0,2,0,5,2,2],
  #[45,1,0,0,0,0,2,6,10],
  #[31,0,0,0,1,2,6,6,10],
  #[38,0,0,1,0,1,6,2,2],
  #[43,2,0,0,0,0,2,6,10],
  #[29,1,0,0,1,2,6,6,10],
  #[36,1,0,1,0,1,6,3,4],
  #[44,0,1,0,0,0,3,6,10],
  #[28,0,0,2,0,2,6,5,8],
  #[35,0,1,0,2,0,5,3,4],
  #[42,1,1,0,0,0,3,6,10],
  #[28,0,1,0,1,2,6,6,10],
  #[36,0,1,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 30 59 := by
  apply bounded_of_rows 15 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

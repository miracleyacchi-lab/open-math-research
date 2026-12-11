import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w66 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,4,6],
  #[47,1,0,1,0,0,4,5,8],
  #[43,1,1,0,1,0,5,6,10],
  #[43,0,0,1,0,1,6,6,10],
  #[39,0,1,0,1,1,6,6,10],
  #[37,0,0,0,2,1,6,6,10],
  #[33,0,0,2,0,2,6,6,10],
  #[30,1,1,0,0,3,6,6,10],
  #[28,1,0,0,1,3,6,6,10],
  #[27,0,1,0,0,4,6,3,4],
  #[46,2,1,0,0,0,3,4,6],
  #[45,0,0,2,0,0,4,6,10],
  #[42,1,1,0,0,1,6,6,10],
  #[40,1,0,0,1,1,6,6,10],
  #[38,0,1,0,0,2,6,6,10],
  #[36,0,0,0,1,2,6,6,10],
  #[33,2,0,0,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_66 : BoundedSquare 34 66 := by
  apply bounded_of_rows 17 66 w66
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w67 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,3,4],
  #[47,2,1,0,0,0,3,5,8],
  #[49,0,0,0,1,0,5,6,10],
  #[48,0,0,0,0,1,6,5,8],
  #[44,0,0,0,2,0,5,6,10],
  #[43,0,0,0,1,1,6,6,10],
  #[42,0,0,0,0,2,6,6,10],
  #[38,0,0,0,2,1,6,6,10],
  #[37,0,0,0,1,2,6,6,10],
  #[36,0,0,0,0,3,6,6,10],
  #[32,0,0,0,2,2,6,6,10],
  #[31,0,0,0,1,3,6,6,10],
  #[30,0,0,0,0,4,6,6,10],
  #[27,0,0,0,2,3,6,3,4],
  #[49,1,1,0,0,0,3,4,6],
  #[47,0,1,1,0,0,4,5,8],
  #[45,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_67 : BoundedSquare 34 67 := by
  apply bounded_of_rows 17 67 w67
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

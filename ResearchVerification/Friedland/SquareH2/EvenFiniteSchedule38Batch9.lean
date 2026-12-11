import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w74 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,6,10],
  #[41,0,1,0,2,1,6,3,4],
  #[56,0,1,0,0,0,3,6,10],
  #[41,1,0,0,1,2,6,4,6],
  #[55,0,0,1,0,0,4,6,10],
  #[38,1,1,0,1,2,6,4,6],
  #[52,0,1,1,0,0,4,6,10],
  #[38,2,0,0,0,3,6,4,6],
  #[51,0,0,2,0,0,4,6,10],
  #[38,0,0,0,2,2,6,6,10],
  #[53,0,0,0,0,1,6,6,10],
  #[35,0,1,0,2,2,6,6,10],
  #[50,0,1,0,0,1,6,6,10],
  #[35,1,0,0,1,3,6,6,10],
  #[49,0,0,1,0,1,6,6,10],
  #[32,1,1,0,1,3,6,6,10],
  #[46,0,1,1,0,1,6,6,10],
  #[32,2,0,0,0,4,6,6,10],
  #[46,0,0,2,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_74 : BoundedSquare 38 74 := by
  apply bounded_of_rows 19 74 w74
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w75 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,10],
  #[44,0,0,0,2,1,6,6,10],
  #[32,0,0,0,1,4,6,6,10],
  #[46,1,0,0,0,2,6,6,10],
  #[33,0,0,1,0,4,6,6,10],
  #[46,0,0,2,0,1,6,6,10],
  #[33,2,0,0,0,4,6,5,8],
  #[47,0,1,0,2,0,5,6,10],
  #[35,0,1,0,1,3,6,6,10],
  #[49,1,1,0,0,1,6,6,10],
  #[36,0,1,1,0,3,6,6,10],
  #[54,0,0,0,0,1,6,6,10],
  #[39,0,0,0,2,2,6,5,8],
  #[53,1,0,0,1,0,5,6,10],
  #[41,1,0,0,0,3,6,4,6],
  #[54,1,0,1,0,0,4,6,10],
  #[41,0,0,2,0,2,6,3,4],
  #[57,0,1,0,0,0,3,6,10],
  #[43,0,1,0,2,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_75 : BoundedSquare 38 75 := by
  apply bounded_of_rows 19 75 w75
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

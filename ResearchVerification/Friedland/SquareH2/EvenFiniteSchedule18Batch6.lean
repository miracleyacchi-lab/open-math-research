import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w65 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,4,6],
  #[18,2,0,9,0,0,4,4,6],
  #[26,0,0,8,0,0,4,4,6],
  #[29,1,1,6,0,0,4,4,6],
  #[34,2,0,5,0,0,4,4,6],
  #[42,0,0,4,0,0,4,4,6],
  #[45,1,1,2,0,0,4,4,6],
  #[50,2,0,1,0,0,4,1,1],
  #[58,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 18 65 := by
  apply bounded_of_rows 9 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w75 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,4,6],
  #[29,0,1,9,0,0,4,4,6],
  #[39,1,1,6,0,0,4,4,6],
  #[49,2,1,3,0,0,4,4,6],
  #[63,0,0,1,0,0,4,4,6],
  #[25,0,1,10,0,0,4,4,6],
  #[35,1,1,7,0,0,4,4,6],
  #[45,2,1,4,0,0,4,4,6],
  #[60,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_75 : BoundedSquare 18 75 := by
  apply bounded_of_rows 9 75 w75
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w76 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,4,6],
  #[30,0,1,9,0,0,4,4,6],
  #[42,0,1,6,0,0,4,4,6],
  #[54,0,1,3,0,0,4,3,4],
  #[65,0,1,0,0,0,3,4,6],
  #[29,0,0,10,0,0,4,4,6],
  #[41,0,0,7,0,0,4,4,6],
  #[53,0,0,4,0,0,4,4,6],
  #[65,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_76 : BoundedSquare 18 76 := by
  apply bounded_of_rows 9 76 w76
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

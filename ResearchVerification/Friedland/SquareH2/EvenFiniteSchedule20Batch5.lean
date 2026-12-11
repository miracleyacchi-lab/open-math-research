import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w46 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],
  #[23,0,1,3,0,0,4,4,6],
  #[11,0,0,7,0,0,4,4,6],
  #[26,0,0,3,0,0,4,4,6],
  #[12,0,1,6,0,0,4,4,6],
  #[27,0,1,2,0,0,4,4,6],
  #[15,0,0,6,0,0,4,4,6],
  #[30,0,0,2,0,0,4,4,6],
  #[16,0,1,5,0,0,4,4,6],
  #[32,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 20 46 := by
  apply bounded_of_rows 10 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,6],
  #[27,1,0,3,0,0,4,4,6],
  #[14,2,0,6,0,0,4,4,6],
  #[34,0,1,1,0,0,4,4,6],
  #[20,1,1,4,0,0,4,4,6],
  #[7,2,1,7,0,0,4,4,6],
  #[29,0,0,3,0,0,4,4,6],
  #[16,1,0,6,0,0,4,4,6],
  #[33,2,0,1,0,0,4,4,6],
  #[23,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 20 49 := by
  apply bounded_of_rows 10 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,4,6],
  #[30,0,0,3,0,0,4,4,6],
  #[19,0,0,6,0,0,4,3,4],
  #[35,2,1,0,0,0,3,4,6],
  #[23,2,1,3,0,0,4,4,6],
  #[12,2,1,6,0,0,4,4,6],
  #[33,1,1,1,0,0,4,4,6],
  #[21,1,1,4,0,0,4,4,6],
  #[10,1,1,7,0,0,4,4,6],
  #[32,0,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 20 50 := by
  apply bounded_of_rows 10 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

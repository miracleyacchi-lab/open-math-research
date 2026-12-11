import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w52 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,4,6],
  #[32,0,1,1,0,0,4,6,10],
  #[30,0,1,0,0,1,6,6,10],
  #[25,0,0,2,0,1,6,6,10],
  #[23,0,0,1,0,2,6,6,10],
  #[22,0,0,0,0,3,6,3,4],
  #[36,0,1,0,0,0,3,4,6],
  #[31,0,0,2,0,0,4,6,10],
  #[29,0,0,1,0,1,6,6,10],
  #[27,0,0,0,0,2,6,6,10],
  #[20,0,1,1,0,2,6,6,10],
  #[19,0,1,0,0,3,6,4,6],
  #[35,0,0,1,0,0,4,6,10],
  #[33,0,0,0,0,1,6,6,10],
  #[26,0,1,1,0,1,6,6,10],
  #[24,0,1,0,0,2,6,6,10],
  #[20,0,0,2,0,2,6,1,1],
  #[40,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 36 52 := by
  apply bounded_of_rows 18 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,4,6],
  #[36,0,0,1,0,0,4,4,6],
  #[32,0,0,2,0,0,4,6,10],
  #[31,0,1,0,0,1,6,6,10],
  #[27,0,1,1,0,1,6,6,10],
  #[28,0,0,0,0,2,6,6,10],
  #[24,0,0,1,0,2,6,6,10],
  #[20,0,0,2,0,2,6,6,10],
  #[20,0,1,0,0,3,6,2,2],
  #[36,2,0,0,0,0,2,4,6],
  #[32,2,0,1,0,0,4,5,8],
  #[30,1,1,0,1,0,5,5,8],
  #[30,0,0,0,2,0,5,6,10],
  #[27,1,0,0,1,1,6,6,10],
  #[24,2,0,0,0,2,6,6,10],
  #[21,0,1,0,2,1,6,6,10],
  #[18,1,1,0,1,2,6,6,10],
  #[20,0,0,0,2,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 36 53 := by
  apply bounded_of_rows 18 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,3,4],
  #[38,0,1,0,0,0,3,4,6],
  #[37,0,0,1,0,0,4,4,6],
  #[34,0,1,1,0,0,4,4,6],
  #[33,0,0,2,0,0,4,6,10],
  #[35,0,0,0,0,1,6,6,10],
  #[32,0,1,0,0,1,6,6,10],
  #[31,0,0,1,0,1,6,6,10],
  #[28,0,1,1,0,1,6,6,10],
  #[27,0,0,2,0,1,6,6,10],
  #[29,0,0,0,0,2,6,6,10],
  #[26,0,1,0,0,2,6,6,10],
  #[25,0,0,1,0,2,6,6,10],
  #[22,0,1,1,0,2,6,6,10],
  #[21,0,0,2,0,2,6,6,10],
  #[23,0,0,0,0,3,6,6,10],
  #[20,0,1,0,0,3,6,6,10],
  #[21,0,0,1,0,3,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 36 54 := by
  apply bounded_of_rows 18 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[42,0,0,0,0,0,1,1,1],
  #[43,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 36 55 := by
  apply bounded_of_rows 18 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36

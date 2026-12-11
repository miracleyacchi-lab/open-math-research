import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w46 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,2,2],
  #[29,2,0,0,0,0,2,3,4],
  #[28,1,1,0,0,0,3,4,6],
  #[29,0,0,1,0,0,4,4,6],
  #[25,2,0,1,0,0,4,5,8],
  #[28,0,0,0,1,0,5,4,6],
  #[25,0,0,2,0,0,4,5,8],
  #[23,1,1,0,1,0,5,6,10],
  #[25,1,0,0,0,1,6,6,10],
  #[24,0,1,0,0,1,6,5,8],
  #[23,0,0,0,2,0,5,6,10],
  #[21,1,0,1,0,1,6,6,10],
  #[20,0,1,1,0,1,6,6,10],
  #[20,1,0,0,1,1,6,6,10],
  #[19,0,1,0,1,1,6,6,10],
  #[21,0,0,0,0,2,6,6,10],
  #[17,2,0,0,0,2,6,6,10],
  #[16,1,1,0,0,2,6,6,10],
  #[19,0,0,1,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 38 46 := by
  apply bounded_of_rows 19 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,6,10],
  #[16,0,0,0,0,3,6,6,10],
  #[12,1,1,0,1,2,6,6,10],
  #[14,0,1,0,1,2,6,6,10],
  #[14,0,0,2,0,2,6,6,10],
  #[15,1,0,0,1,2,6,6,10],
  #[17,0,0,0,1,2,6,6,10],
  #[15,0,1,1,0,2,6,6,10],
  #[15,0,1,0,2,1,6,6,10],
  #[16,1,0,1,0,2,6,6,10],
  #[18,0,0,1,0,2,6,6,10],
  #[18,0,0,0,2,1,6,6,10],
  #[17,1,1,0,0,2,6,6,10],
  #[19,0,1,0,0,2,6,6,10],
  #[18,2,0,0,0,2,6,6,10],
  #[20,1,0,0,0,2,6,6,10],
  #[22,0,0,0,0,2,6,6,10],
  #[18,1,1,0,1,1,6,6,10],
  #[21,0,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 38 47 := by
  apply bounded_of_rows 19 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,6,10],
  #[15,0,0,2,0,2,6,6,10],
  #[17,1,0,1,0,2,6,6,10],
  #[19,2,0,0,0,2,6,6,10],
  #[21,0,0,2,0,1,6,6,10],
  #[23,1,0,1,0,1,6,6,10],
  #[25,2,0,0,0,1,6,4,6],
  #[27,0,0,2,0,0,4,4,6],
  #[29,1,0,1,0,0,4,2,2],
  #[30,2,0,0,0,0,2,6,10],
  #[13,1,1,0,1,2,6,6,10],
  #[16,0,1,1,0,2,6,6,10],
  #[18,1,1,0,0,2,6,6,10],
  #[19,1,1,0,1,1,6,6,10],
  #[22,0,1,1,0,1,6,6,10],
  #[24,1,1,0,0,1,6,5,8],
  #[25,1,1,0,1,0,5,4,6],
  #[28,0,1,1,0,0,4,3,4],
  #[31,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 38 48 := by
  apply bounded_of_rows 19 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,10],
  #[19,0,0,0,1,2,6,6,10],
  #[20,2,0,0,0,2,6,6,10],
  #[23,0,1,1,0,1,6,6,10],
  #[28,1,0,0,0,1,6,4,6],
  #[28,2,0,1,0,0,4,1,1],
  #[35,0,0,0,0,0,1,6,10],
  #[19,0,0,0,1,2,6,6,10],
  #[20,2,0,0,0,2,6,6,10],
  #[23,0,1,1,0,1,6,6,10],
  #[28,1,0,0,0,1,6,4,6],
  #[28,2,0,1,0,0,4,1,1],
  #[35,0,0,0,0,0,1,6,10],
  #[19,0,0,0,1,2,6,6,10],
  #[20,2,0,0,0,2,6,6,10],
  #[23,0,1,1,0,1,6,6,10],
  #[28,1,0,0,0,1,6,4,6],
  #[28,2,0,1,0,0,4,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 38 49 := by
  apply bounded_of_rows 19 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38

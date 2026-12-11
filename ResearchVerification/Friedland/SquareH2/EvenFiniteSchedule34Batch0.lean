import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w34 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,3,4],
  #[20,0,1,0,0,0,3,4,6],
  #[19,0,0,1,0,0,4,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[15,0,0,2,0,0,4,4,6],
  #[12,0,1,2,0,0,4,4,6],
  #[11,0,0,3,0,0,4,5,8],
  #[11,1,0,0,2,0,5,5,8],
  #[8,1,1,0,2,0,5,5,8],
  #[7,1,0,1,2,0,5,5,8],
  #[9,0,0,0,3,0,5,1,1],
  #[23,0,0,0,0,0,1,3,4],
  #[20,0,1,0,0,0,3,4,6],
  #[19,0,0,1,0,0,4,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[15,0,0,2,0,0,4,4,6],
  #[14,0,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 34 34 := by
  apply bounded_of_rows 17 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 34 35 := by
  apply bounded_of_rows 17 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,5,8],
  #[7,0,0,2,2,0,5,5,8],
  #[8,0,1,1,2,0,5,5,8],
  #[11,0,0,1,2,0,5,5,8],
  #[12,0,1,0,2,0,5,5,8],
  #[15,0,0,0,2,0,5,5,8],
  #[14,1,0,1,1,0,5,5,8],
  #[15,1,1,0,1,0,5,5,8],
  #[18,1,0,0,1,0,5,4,6],
  #[17,2,0,1,0,0,4,3,4],
  #[18,2,1,0,0,0,3,2,2],
  #[20,2,0,0,0,0,2,5,8],
  #[5,1,1,0,3,0,5,5,8],
  #[8,1,0,0,3,0,5,5,8],
  #[8,0,0,3,1,0,5,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[13,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 34 36 := by
  apply bounded_of_rows 17 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],
  #[9,0,1,1,2,0,5,5,8],
  #[13,0,0,2,1,0,5,6,10],
  #[20,0,0,0,0,1,6,4,6],
  #[18,2,0,1,0,0,4,2,2],
  #[23,1,0,0,0,0,2,5,8],
  #[11,0,0,0,3,0,5,5,8],
  #[13,0,1,0,2,0,5,6,10],
  #[18,1,0,0,0,1,6,4,6],
  #[19,0,1,1,0,0,4,2,2],
  #[21,2,0,0,0,0,2,5,8],
  #[9,1,0,0,3,0,5,5,8],
  #[11,1,1,0,2,0,5,5,8],
  #[15,1,0,1,1,0,5,5,8],
  #[21,0,0,0,1,0,5,3,4],
  #[22,0,1,0,0,0,3,5,8],
  #[10,0,0,2,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 34 37 := by
  apply bounded_of_rows 17 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34

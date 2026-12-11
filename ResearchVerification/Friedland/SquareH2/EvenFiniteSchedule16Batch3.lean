import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w33 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,2],
  #[13,7,0,0,0,0,2,3,4],
  #[11,2,4,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[13,7,0,0,0,0,2,3,4],
  #[11,2,4,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 16 33 := by
  apply bounded_of_rows 8 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[4,12,0,0,0,0,2,3,4],
  #[10,0,6,0,0,0,3,3,4],
  #[5,0,8,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[5,12,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 16 34 := by
  apply bounded_of_rows 8 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],
  #[26,1,1,0,0,0,3,3,4],
  #[21,2,2,0,0,0,3,3,4],
  #[19,0,4,0,0,0,3,3,4],
  #[14,1,5,0,0,0,3,3,4],
  #[9,2,6,0,0,0,3,3,4],
  #[7,0,8,0,0,0,3,3,4],
  #[3,1,9,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 16 37 := by
  apply bounded_of_rows 8 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,3,4],
  #[29,0,1,0,0,0,3,3,4],
  #[26,0,2,0,0,0,3,3,4],
  #[23,0,3,0,0,0,3,3,4],
  #[20,0,4,0,0,0,3,3,4],
  #[17,0,5,0,0,0,3,3,4],
  #[14,0,6,0,0,0,3,3,4],
  #[12,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 16 38 := by
  apply bounded_of_rows 8 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

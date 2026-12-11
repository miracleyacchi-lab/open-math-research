import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w27 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,2],
  #[18,2,0,0,0,0,2,3,4],
  #[17,1,1,0,0,0,3,3,4],
  #[16,0,2,0,0,0,3,3,4],
  #[12,2,2,0,0,0,3,3,4],
  #[11,1,3,0,0,0,3,3,4],
  #[11,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 14 27 := by
  apply bounded_of_rows 7 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 14 30 := by
  apply bounded_of_rows 7 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 14 31 := by
  apply bounded_of_rows 7 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,4],
  #[1,0,10,0,0,0,3,3,4],
  #[5,1,8,0,0,0,3,3,4],
  #[9,2,6,0,0,0,3,3,4],
  #[16,0,5,0,0,0,3,3,4],
  #[20,1,3,0,0,0,3,3,4],
  #[24,2,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 14 36 := by
  apply bounded_of_rows 7 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

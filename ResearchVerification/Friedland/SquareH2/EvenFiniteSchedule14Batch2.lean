import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w58 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,3,4],
  #[19,2,10,0,0,0,3,3,4],
  #[44,1,2,0,0,0,3,3,4],
  #[14,0,13,0,0,0,3,3,4],
  #[36,2,4,0,0,0,3,3,4],
  #[6,1,15,0,0,0,3,3,4],
  #[32,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 14 58 := by
  apply bounded_of_rows 7 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w78 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,3,4],
  #[39,0,11,0,0,0,3,3,4],
  #[7,0,22,0,0,0,3,3,4],
  #[49,1,7,0,0,0,3,3,4],
  #[17,1,18,0,0,0,3,3,4],
  #[59,2,3,0,0,0,3,3,4],
  #[27,2,14,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_78 : BoundedSquare 14 78 := by
  apply bounded_of_rows 7 78 w78
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w79 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,3,4],
  #[40,0,11,0,0,0,3,3,4],
  #[8,0,22,0,0,0,3,3,4],
  #[52,0,7,0,0,0,3,3,4],
  #[20,0,18,0,0,0,3,3,4],
  #[64,0,3,0,0,0,3,3,4],
  #[32,0,14,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_79 : BoundedSquare 14 79 := by
  apply bounded_of_rows 7 79 w79
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w120 : Array (Array ℕ) := #[#[114,0,0,0,0,0,1,3,4],
  #[79,1,11,0,0,0,3,3,4],
  #[44,2,22,0,0,0,3,3,4],
  #[13,0,34,0,0,0,3,3,4],
  #[95,2,5,0,0,0,3,3,4],
  #[63,0,17,0,0,0,3,3,4],
  #[29,1,28,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_120 : BoundedSquare 14 120 := by
  apply bounded_of_rows 7 120 w120
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

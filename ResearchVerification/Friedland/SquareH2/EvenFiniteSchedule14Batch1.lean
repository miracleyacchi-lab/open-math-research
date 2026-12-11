import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w37 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],
  #[2,0,10,0,0,0,3,3,4],
  #[8,0,8,0,0,0,3,3,4],
  #[14,0,6,0,0,0,3,3,4],
  #[20,0,4,0,0,0,3,3,4],
  #[26,0,2,0,0,0,3,1,1],
  #[32,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 14 37 := by
  apply bounded_of_rows 7 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,3,4],
  #[8,1,10,0,0,0,3,3,4],
  #[22,0,6,0,0,0,3,3,4],
  #[32,2,1,0,0,0,3,3,4],
  #[4,0,12,0,0,0,3,3,4],
  #[15,2,7,0,0,0,3,3,4],
  #[29,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 14 45 := by
  apply bounded_of_rows 7 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,3,4],
  #[9,1,10,0,0,0,3,3,4],
  #[22,2,5,0,0,0,3,3,4],
  #[37,0,1,0,0,0,3,3,4],
  #[6,1,11,0,0,0,3,3,4],
  #[19,2,6,0,0,0,3,3,4],
  #[35,0,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 14 46 := by
  apply bounded_of_rows 7 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,3,4],
  #[18,2,10,0,0,0,3,3,4],
  #[41,2,2,0,0,0,3,3,4],
  #[11,1,13,0,0,0,3,3,4],
  #[34,1,5,0,0,0,3,3,4],
  #[4,0,16,0,0,0,3,3,4],
  #[28,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 14 57 := by
  apply bounded_of_rows 7 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

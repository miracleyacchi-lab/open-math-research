import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,2,2],
  #[19,2,0,0,0,0,2,3,4],
  #[18,1,1,0,0,0,3,4,6],
  #[19,0,0,1,0,0,4,4,6],
  #[15,2,0,1,0,0,4,4,6],
  #[14,1,1,1,0,0,4,4,6],
  #[15,0,0,2,0,0,4,4,6],
  #[11,2,0,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[12,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 20 30 := by
  apply bounded_of_rows 10 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,1,1],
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
theorem square_31 : BoundedSquare 20 31 := by
  apply bounded_of_rows 10 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1],
  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 20 32 := by
  apply bounded_of_rows 10 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 20 33 := by
  apply bounded_of_rows 10 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w40 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[15,1,0,4,0,0,4,4,6],
  #[21,2,1,1,0,0,4,4,6],
  #[9,0,0,6,0,0,4,4,6],
  #[16,1,1,3,0,0,4,4,6],
  #[24,2,0,1,0,0,4,4,6],
  #[10,0,1,5,0,0,4,4,6],
  #[19,1,0,3,0,0,4,3,4],
  #[25,2,1,0,0,0,3,4,6],
  #[14,0,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 20 40 := by
  apply bounded_of_rows 10 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,6],
  #[19,0,0,4,0,0,4,4,6],
  #[28,1,0,1,0,0,4,4,6],
  #[13,1,0,5,0,0,4,4,6],
  #[22,2,0,2,0,0,4,4,6],
  #[7,2,0,6,0,0,4,4,6],
  #[20,0,1,3,0,0,4,3,4],
  #[29,1,1,0,0,0,3,4,6],
  #[14,1,1,4,0,0,4,4,6],
  #[24,2,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 20 42 := by
  apply bounded_of_rows 10 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,6],
  #[17,2,1,3,0,0,4,3,4],
  #[30,1,1,0,0,0,3,4,6],
  #[17,0,1,4,0,0,4,4,6],
  #[27,2,0,1,0,0,4,4,6],
  #[14,1,0,5,0,0,4,4,6],
  #[27,0,0,2,0,0,4,4,6],
  #[9,2,1,5,0,0,4,4,6],
  #[22,1,1,2,0,0,4,4,6],
  #[10,0,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 20 43 := by
  apply bounded_of_rows 10 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,6],
  #[21,1,1,3,0,0,4,1,1],
  #[37,0,0,0,0,0,1,4,6],
  #[21,1,1,3,0,0,4,1,1],
  #[37,0,0,0,0,0,1,4,6],
  #[21,1,1,3,0,0,4,1,1],
  #[37,0,0,0,0,0,1,4,6],
  #[21,1,1,3,0,0,4,1,1],
  #[37,0,0,0,0,0,1,4,6],
  #[21,1,1,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 20 45 := by
  apply bounded_of_rows 10 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w91 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_91 : BoundedSquare 16 91 := by
  apply bounded_of_rows 8 91 w91
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w92 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_92 : BoundedSquare 16 92 := by
  apply bounded_of_rows 8 92 w92
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w124 : Array (Array ℕ) := #[#[117,0,0,0,0,0,1,4,6],
  #[84,1,1,7,0,0,4,3,4],
  #[24,2,30,0,0,0,3,4,6],
  #[106,0,1,2,0,0,4,4,6],
  #[75,1,0,10,0,0,4,3,4],
  #[9,2,35,0,0,0,3,4,6],
  #[97,0,0,5,0,0,4,4,6],
  #[65,1,1,12,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_124 : BoundedSquare 16 124 := by
  apply bounded_of_rows 8 124 w124
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w125 : Array (Array ℕ) := #[#[118,0,0,0,0,0,1,4,6],
  #[85,1,1,7,0,0,4,4,6],
  #[55,2,0,15,0,0,4,4,6],
  #[106,2,0,2,0,0,4,4,6],
  #[78,0,0,10,0,0,4,3,4],
  #[12,1,35,0,0,0,3,4,6],
  #[97,1,1,4,0,0,4,4,6],
  #[67,2,0,12,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_125 : BoundedSquare 16 125 := by
  apply bounded_of_rows 8 125 w125
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

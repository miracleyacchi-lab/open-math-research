import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w189 : Array (Array ℕ) := #[#[182,0,0,0,0,0,1,4,6],
  #[147,2,1,7,0,0,4,4,6],
  #[117,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,1,1],
  #[182,0,0,0,0,0,1,4,6],
  #[147,2,1,7,0,0,4,4,6],
  #[117,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_189 : BoundedSquare 16 189 := by
  apply bounded_of_rows 8 189 w189
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w190 : Array (Array ℕ) := #[#[183,0,0,0,0,0,1,4,6],
  #[148,2,1,7,0,0,4,4,6],
  #[118,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,4,6],
  #[56,2,0,31,0,0,4,4,6],
  #[150,1,1,7,0,0,4,4,6],
  #[120,0,1,15,0,0,4,4,6],
  #[88,2,0,23,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_190 : BoundedSquare 16 190 := by
  apply bounded_of_rows 8 190 w190
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

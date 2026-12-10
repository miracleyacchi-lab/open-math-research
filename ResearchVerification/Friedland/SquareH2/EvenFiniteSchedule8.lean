import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule8

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w8 : Array (Array ℕ) := #[#[6,0,0,0,0,0,1,1,1],\n  #[6,0,0,0,0,0,1,1,1],\n  #[6,0,0,0,0,0,1,1,1],\n  #[6,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_8 : BoundedSquare 8 8 := by
  apply bounded_of_rows 4 8 w8
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_8

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule8

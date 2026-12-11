import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule12

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w21 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_21 : BoundedSquare 12 21 := by
  apply bounded_of_rows 6 21 w21
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule12

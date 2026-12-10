import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors16
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w385 : Array (Array ℕ) := #[#[378,0,0,0,0,0,4,4,6],
  #[346,0,0,8,0,0,4,4,6],
  #[314,0,0,16,0,0,4,4,6],
  #[282,0,0,24,0,0,4,4,6],
  #[250,0,0,32,0,0,4,4,6],
  #[218,0,0,40,0,0,4,4,6],
  #[186,0,0,48,0,0,4,4,6],
  #[155,0,0,56,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_385 : BoundedSquare 16 385 := by
  apply bounded_of_rows 8 385 w385
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w386 : Array (Array ℕ) := #[#[379,0,0,0,0,0,4,4,6],
  #[347,0,0,8,0,0,4,4,6],
  #[315,0,0,16,0,0,4,4,6],
  #[283,0,0,24,0,0,4,4,6],
  #[251,0,0,32,0,0,4,4,6],
  #[219,0,0,40,0,0,4,4,6],
  #[187,0,0,48,0,0,4,4,6],
  #[156,0,0,56,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_386 : BoundedSquare 16 386 := by
  apply bounded_of_rows 8 386 w386
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_385

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors16

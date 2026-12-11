import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w801 : Array (Array ℕ) := #[#[792,0,0,0,0,0,4,4,6],
  #[736,2,0,13,0,0,4,4,6],
  #[683,1,1,26,0,0,4,4,6],
  #[632,0,0,40,0,0,4,4,6],
  #[576,2,0,53,0,0,4,4,6],
  #[523,1,1,66,0,0,4,4,6],
  #[472,0,0,80,0,0,4,4,6],
  #[416,2,0,93,0,0,4,4,6],
  #[363,1,1,106,0,0,4,4,6],
  #[313,0,0,120,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_801 : BoundedSquare 20 801 := by
  apply bounded_of_rows 10 801 w801
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w802 : Array (Array ℕ) := #[#[793,0,0,0,0,0,4,4,6],
  #[737,2,0,13,0,0,4,4,6],
  #[684,1,1,26,0,0,4,4,6],
  #[633,0,0,40,0,0,4,4,6],
  #[577,2,0,53,0,0,4,4,6],
  #[524,1,1,66,0,0,4,4,6],
  #[473,0,0,80,0,0,4,4,6],
  #[417,2,0,93,0,0,4,4,6],
  #[364,1,1,106,0,0,4,4,6],
  #[314,0,0,120,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_802 : BoundedSquare 20 802 := by
  apply bounded_of_rows 10 802 w802
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

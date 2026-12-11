import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w280 : Array (Array ℕ) := #[#[272,0,0,0,0,0,4,4,6],
  #[228,2,0,10,0,0,4,4,6],
  #[187,1,1,20,0,0,4,4,6],
  #[148,0,0,31,0,0,4,4,6],
  #[105,2,0,41,0,0,4,4,6],
  #[250,1,0,5,0,0,4,4,6],
  #[209,0,1,15,0,0,4,4,6],
  #[165,2,1,25,0,0,4,4,6],
  #[127,1,0,36,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_280 : BoundedSquare 18 280 := by
  apply bounded_of_rows 9 280 w280
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w281 : Array (Array ℕ) := #[#[273,0,0,0,0,0,4,4,6],
  #[229,2,0,10,0,0,4,4,6],
  #[188,1,1,20,0,0,4,4,6],
  #[149,0,0,31,0,0,4,4,6],
  #[106,2,0,41,0,0,4,4,6],
  #[253,0,0,5,0,0,4,4,6],
  #[209,2,0,15,0,0,4,4,6],
  #[168,1,1,25,0,0,4,4,6],
  #[130,0,0,36,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_281 : BoundedSquare 18 281 := by
  apply bounded_of_rows 9 281 w281
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w568 : Array (Array ℕ) := #[#[560,0,0,0,0,0,4,4,6],
  #[517,0,1,10,0,0,4,4,6],
  #[476,0,0,21,0,0,4,4,6],
  #[433,0,1,31,0,0,4,4,6],
  #[392,0,0,42,0,0,4,4,6],
  #[349,0,1,52,0,0,4,4,6],
  #[308,0,0,63,0,0,4,4,6],
  #[265,0,1,73,0,0,4,4,6],
  #[225,0,0,84,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_568 : BoundedSquare 18 568 := by
  apply bounded_of_rows 9 568 w568
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w569 : Array (Array ℕ) := #[#[561,0,0,0,0,0,4,4,6],
  #[518,0,1,10,0,0,4,4,6],
  #[477,0,0,21,0,0,4,4,6],
  #[434,0,1,31,0,0,4,4,6],
  #[393,0,0,42,0,0,4,4,6],
  #[350,0,1,52,0,0,4,4,6],
  #[309,0,0,63,0,0,4,4,6],
  #[266,0,1,73,0,0,4,4,6],
  #[226,0,0,84,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_569 : BoundedSquare 18 569 := by
  apply bounded_of_rows 9 569 w569
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18

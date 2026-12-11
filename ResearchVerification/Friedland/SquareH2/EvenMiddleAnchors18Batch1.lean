import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w136 : Array (Array ℕ) := #[#[128,0,0,0,0,0,4,4,6],
  #[88,0,0,10,0,0,4,4,6],
  #[49,0,0,20,0,0,4,4,6],
  #[97,0,1,7,0,0,4,4,6],
  #[58,0,1,17,0,0,4,4,6],
  #[108,0,0,5,0,0,4,4,6],
  #[69,0,0,15,0,0,4,4,6],
  #[117,0,1,2,0,0,4,4,6],
  #[78,0,1,12,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_136 : BoundedSquare 18 136 := by
  apply bounded_of_rows 9 136 w136
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w137 : Array (Array ℕ) := #[#[129,0,0,0,0,0,4,4,6],
  #[89,0,0,10,0,0,4,4,6],
  #[50,0,0,20,0,0,4,4,6],
  #[97,2,0,7,0,0,4,4,6],
  #[58,2,0,17,0,0,4,4,6],
  #[108,1,1,4,0,0,4,4,6],
  #[69,1,1,14,0,0,4,4,6],
  #[121,0,0,2,0,0,4,4,6],
  #[82,0,0,12,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_137 : BoundedSquare 18 137 := by
  apply bounded_of_rows 9 137 w137
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w184 : Array (Array ℕ) := #[#[176,0,0,0,0,0,4,4,6],
  #[134,1,0,10,0,0,4,4,6],
  #[93,2,0,20,0,0,4,4,6],
  #[176,0,0,0,0,0,4,4,6],
  #[134,1,0,10,0,0,4,4,6],
  #[93,2,0,20,0,0,4,4,6],
  #[176,0,0,0,0,0,4,4,6],
  #[134,1,0,10,0,0,4,4,6],
  #[93,2,0,20,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_184 : BoundedSquare 18 184 := by
  apply bounded_of_rows 9 184 w184
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w185 : Array (Array ℕ) := #[#[177,0,0,0,0,0,4,4,6],
  #[135,1,0,10,0,0,4,4,6],
  #[93,2,0,20,0,0,4,4,6],
  #[55,0,1,30,0,0,4,4,6],
  #[137,0,0,10,0,0,4,4,6],
  #[95,1,0,20,0,0,4,4,6],
  #[54,2,0,30,0,0,4,4,6],
  #[134,2,1,9,0,0,4,4,6],
  #[98,0,0,20,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_185 : BoundedSquare 18 185 := by
  apply bounded_of_rows 9 185 w185
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18

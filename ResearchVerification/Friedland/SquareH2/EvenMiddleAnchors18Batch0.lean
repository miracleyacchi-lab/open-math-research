import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w88 : Array (Array ℕ) := #[#[80,0,0,0,0,0,4,4,6],
  #[40,1,1,9,0,0,4,4,6],
  #[58,2,1,4,0,0,4,4,6],
  #[80,0,0,0,0,0,4,4,6],
  #[40,1,1,9,0,0,4,4,6],
  #[58,2,1,4,0,0,4,4,6],
  #[80,0,0,0,0,0,4,4,6],
  #[40,1,1,9,0,0,4,4,6],
  #[58,2,1,4,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_88 : BoundedSquare 18 88 := by
  apply bounded_of_rows 9 88 w88
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w89 : Array (Array ℕ) := #[#[81,0,0,0,0,0,4,4,6],
  #[41,1,1,9,0,0,4,4,6],
  #[60,1,1,4,0,0,4,4,6],
  #[22,2,0,14,0,0,4,4,6],
  #[42,2,0,9,0,0,4,4,6],
  #[61,2,0,4,0,0,4,4,6],
  #[26,0,0,14,0,0,4,4,6],
  #[46,0,0,9,0,0,4,4,6],
  #[66,0,0,4,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_89 : BoundedSquare 18 89 := by
  apply bounded_of_rows 9 89 w89
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w108 : Array (Array ℕ) := #[#[100,0,0,0,0,0,4,4,6],
  #[58,2,1,9,0,0,4,4,6],
  #[89,2,1,1,0,0,4,4,6],
  #[52,1,1,11,0,0,4,4,6],
  #[83,1,1,3,0,0,4,4,6],
  #[46,0,1,13,0,0,4,4,6],
  #[77,0,1,5,0,0,4,4,6],
  #[37,2,0,15,0,0,4,4,6],
  #[69,2,0,7,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_108 : BoundedSquare 18 108 := by
  apply bounded_of_rows 9 108 w108
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w109 : Array (Array ℕ) := #[#[101,0,0,0,0,0,4,4,6],
  #[59,2,1,9,0,0,4,4,6],
  #[92,1,1,1,0,0,4,4,6],
  #[55,0,1,11,0,0,4,4,6],
  #[85,2,0,3,0,0,4,4,6],
  #[48,1,0,13,0,0,4,4,6],
  #[81,0,0,5,0,0,4,4,6],
  #[39,2,1,14,0,0,4,4,6],
  #[73,1,1,6,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_109 : BoundedSquare 18 109 := by
  apply bounded_of_rows 9 109 w109
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w107 : Array (Array ℕ) := #[#[98,0,0,0,0,0,4,4,6],
  #[47,2,0,12,0,0,4,4,6],
  #[71,0,0,7,0,0,4,4,6],
  #[89,1,1,1,0,0,4,4,6],
  #[43,0,0,14,0,0,4,4,6],
  #[62,1,1,8,0,0,4,4,6],
  #[82,2,0,3,0,0,4,4,6],
  #[34,1,1,15,0,0,4,4,6],
  #[55,2,0,10,0,0,4,4,6],
  #[79,0,0,5,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_107 : BoundedSquare 20 107 := by
  apply bounded_of_rows 10 107 w107
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w108 : Array (Array ℕ) := #[#[99,0,0,0,0,0,4,4,6],
  #[48,2,0,12,0,0,4,4,6],
  #[69,2,1,6,0,0,4,4,6],
  #[91,2,0,1,0,0,4,4,6],
  #[43,1,1,13,0,0,4,4,6],
  #[66,1,0,8,0,0,4,4,6],
  #[86,1,1,2,0,0,4,4,6],
  #[40,0,0,15,0,0,4,4,6],
  #[61,0,1,9,0,0,4,4,6],
  #[84,0,0,4,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_108 : BoundedSquare 20 108 := by
  apply bounded_of_rows 10 108 w108
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w126 : Array (Array ℕ) := #[#[117,0,0,0,0,0,4,4,6],
  #[67,0,1,12,0,0,4,4,6],
  #[99,1,0,4,0,0,4,4,6],
  #[49,1,1,16,0,0,4,4,6],
  #[82,2,0,8,0,0,4,4,6],
  #[117,0,0,0,0,0,4,4,6],
  #[67,0,1,12,0,0,4,4,6],
  #[99,1,0,4,0,0,4,4,6],
  #[49,1,1,16,0,0,4,4,6],
  #[82,2,0,8,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_126 : BoundedSquare 20 126 := by
  apply bounded_of_rows 10 126 w126
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w127 : Array (Array ℕ) := #[#[118,0,0,0,0,0,4,4,6],
  #[68,0,1,12,0,0,4,4,6],
  #[102,0,0,4,0,0,4,4,6],
  #[52,0,1,16,0,0,4,4,6],
  #[86,0,0,8,0,0,4,4,6],
  #[36,0,1,20,0,0,4,4,6],
  #[71,0,0,12,0,0,4,4,6],
  #[103,0,1,3,0,0,4,4,6],
  #[55,0,0,16,0,0,4,4,6],
  #[88,0,1,7,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_127 : BoundedSquare 20 127 := by
  apply bounded_of_rows 10 127 w127
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

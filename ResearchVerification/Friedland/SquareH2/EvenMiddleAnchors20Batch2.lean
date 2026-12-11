import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w81 : Array (Array ℕ) := #[#[72,0,0,0,0,0,4,4,6],
  #[25,0,0,12,0,0,4,4,6],
  #[28,1,1,10,0,0,4,4,6],
  #[33,2,0,9,0,0,4,4,6],
  #[41,0,0,8,0,0,4,4,6],
  #[44,1,1,6,0,0,4,4,6],
  #[49,2,0,5,0,0,4,4,6],
  #[57,0,0,4,0,0,4,4,6],
  #[60,1,1,2,0,0,4,4,6],
  #[65,2,0,1,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_81 : BoundedSquare 20 81 := by
  apply bounded_of_rows 10 81 w81
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w82 : Array (Array ℕ) := #[#[73,0,0,0,0,0,4,4,6],
  #[26,0,0,12,0,0,4,4,6],
  #[31,0,1,10,0,0,4,4,6],
  #[38,0,0,9,0,0,4,4,6],
  #[43,0,1,7,0,0,4,4,6],
  #[50,0,0,6,0,0,4,4,6],
  #[55,0,1,4,0,0,4,4,6],
  #[62,0,0,3,0,0,4,4,6],
  #[67,0,1,1,0,0,4,4,6],
  #[74,0,0,0,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_82 : BoundedSquare 20 82 := by
  apply bounded_of_rows 10 82 w82
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w93 : Array (Array ℕ) := #[#[84,0,0,0,0,0,4,4,6],
  #[35,1,0,12,0,0,4,4,6],
  #[49,0,0,9,0,0,4,4,6],
  #[58,2,1,5,0,0,4,4,6],
  #[71,1,1,2,0,0,4,4,6],
  #[22,2,1,14,0,0,4,4,6],
  #[36,1,1,11,0,0,4,4,6],
  #[50,0,1,8,0,0,4,4,6],
  #[61,2,0,5,0,0,4,4,6],
  #[75,1,0,2,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_93 : BoundedSquare 20 93 := by
  apply bounded_of_rows 10 93 w93
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w94 : Array (Array ℕ) := #[#[85,0,0,0,0,0,4,4,6],
  #[36,1,0,12,0,0,4,4,6],
  #[47,2,1,8,0,0,4,4,6],
  #[63,0,1,5,0,0,4,4,6],
  #[75,1,0,2,0,0,4,4,6],
  #[26,2,0,14,0,0,4,4,6],
  #[42,0,0,11,0,0,4,4,6],
  #[53,1,1,7,0,0,4,4,6],
  #[66,2,0,4,0,0,4,4,6],
  #[82,0,0,1,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_94 : BoundedSquare 20 94 := by
  apply bounded_of_rows 10 94 w94
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w65 : Array (Array ℕ) := #[#[57,0,0,0,0,0,4,4,6],
  #[53,0,0,1,0,0,4,4,6],
  #[49,0,0,2,0,0,4,4,6],
  #[45,0,0,3,0,0,4,4,6],
  #[41,0,0,4,0,0,4,4,6],
  #[37,0,0,5,0,0,4,4,6],
  #[33,0,0,6,0,0,4,4,6],
  #[29,0,0,7,0,0,4,4,6],
  #[25,0,0,8,0,0,4,4,6],
  #[22,0,0,9,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 20 65 := by
  apply bounded_of_rows 10 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w66 : Array (Array ℕ) := #[#[58,0,0,0,0,0,4,4,6],
  #[51,2,1,0,0,0,4,4,6],
  #[49,1,1,1,0,0,4,4,6],
  #[47,0,1,2,0,0,4,4,6],
  #[42,2,0,3,0,0,4,4,6],
  #[40,1,0,4,0,0,4,4,6],
  #[38,0,0,5,0,0,4,4,6],
  #[31,2,1,5,0,0,4,4,6],
  #[29,1,1,6,0,0,4,4,6],
  #[28,0,1,7,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_66 : BoundedSquare 20 66 := by
  apply bounded_of_rows 10 66 w66
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w72 : Array (Array ℕ) := #[#[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6],
  #[64,0,0,0,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_72 : BoundedSquare 20 72 := by
  apply bounded_of_rows 10 72 w72
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w73 : Array (Array ℕ) := #[#[64,0,0,0,0,0,4,4,6],
  #[14,2,1,11,0,0,4,4,6],
  #[16,1,1,11,0,0,4,4,6],
  #[18,0,1,11,0,0,4,4,6],
  #[17,2,0,11,0,0,4,4,6],
  #[19,1,0,11,0,0,4,4,6],
  #[21,0,0,11,0,0,4,4,6],
  #[18,2,1,10,0,0,4,4,6],
  #[20,1,1,10,0,0,4,4,6],
  #[23,0,1,10,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_73 : BoundedSquare 20 73 := by
  apply bounded_of_rows 10 73 w73
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w261 : Array (Array ℕ) := #[#[252,0,0,0,0,0,4,4,6],
  #[200,0,0,13,0,0,4,4,6],
  #[148,0,0,26,0,0,4,4,6],
  #[97,0,0,39,0,0,4,4,6],
  #[215,1,1,8,0,0,4,4,6],
  #[163,1,1,21,0,0,4,4,6],
  #[112,1,1,34,0,0,4,4,6],
  #[232,2,0,4,0,0,4,4,6],
  #[180,2,0,17,0,0,4,4,6],
  #[129,2,0,30,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_261 : BoundedSquare 20 261 := by
  apply bounded_of_rows 10 261 w261
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w262 : Array (Array ℕ) := #[#[253,0,0,0,0,0,4,4,6],
  #[201,0,0,13,0,0,4,4,6],
  #[149,0,0,26,0,0,4,4,6],
  #[98,0,0,39,0,0,4,4,6],
  #[218,0,1,8,0,0,4,4,6],
  #[166,0,1,21,0,0,4,4,6],
  #[115,0,1,34,0,0,4,4,6],
  #[237,0,0,4,0,0,4,4,6],
  #[185,0,0,17,0,0,4,4,6],
  #[134,0,0,30,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_262 : BoundedSquare 20 262 := by
  apply bounded_of_rows 10 262 w262
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w396 : Array (Array ℕ) := #[#[387,0,0,0,0,0,4,4,6],
  #[333,1,0,13,0,0,4,4,6],
  #[279,2,0,26,0,0,4,4,6],
  #[228,0,1,39,0,0,4,4,6],
  #[175,1,1,52,0,0,4,4,6],
  #[387,0,0,0,0,0,4,4,6],
  #[333,1,0,13,0,0,4,4,6],
  #[279,2,0,26,0,0,4,4,6],
  #[228,0,1,39,0,0,4,4,6],
  #[175,1,1,52,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_396 : BoundedSquare 20 396 := by
  apply bounded_of_rows 10 396 w396
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w397 : Array (Array ℕ) := #[#[388,0,0,0,0,0,4,4,6],
  #[334,1,0,13,0,0,4,4,6],
  #[280,2,0,26,0,0,4,4,6],
  #[229,0,1,39,0,0,4,4,6],
  #[175,1,1,52,0,0,4,4,6],
  #[122,2,1,65,0,0,4,4,6],
  #[336,0,0,13,0,0,4,4,6],
  #[282,1,0,26,0,0,4,4,6],
  #[228,2,0,39,0,0,4,4,6],
  #[178,0,1,52,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_397 : BoundedSquare 20 397 := by
  apply bounded_of_rows 10 397 w397
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

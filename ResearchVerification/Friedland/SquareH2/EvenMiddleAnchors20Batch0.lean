import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w54 : Array (Array ℕ) := #[#[46,0,0,0,0,0,4,4,6],
  #[35,0,1,2,0,0,4,4,6],
  #[26,0,0,5,0,0,4,4,6],
  #[16,0,1,7,0,0,4,4,6],
  #[40,1,0,1,0,0,4,4,6],
  #[29,1,1,3,0,0,4,4,6],
  #[20,1,0,6,0,0,4,4,6],
  #[10,1,1,8,0,0,4,4,6],
  #[34,2,0,2,0,0,4,4,6],
  #[24,2,1,4,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 20 54 := by
  apply bounded_of_rows 10 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[47,0,0,0,0,0,4,4,6],
  #[35,2,0,2,0,0,4,4,6],
  #[26,1,1,4,0,0,4,4,6],
  #[20,0,0,7,0,0,4,4,6],
  #[43,2,0,0,0,0,4,4,6],
  #[34,1,1,2,0,0,4,4,6],
  #[27,0,0,5,0,0,4,4,6],
  #[16,2,0,7,0,0,4,4,6],
  #[42,1,1,0,0,0,4,4,6],
  #[36,0,0,3,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 20 55 := by
  apply bounded_of_rows 10 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[51,0,0,0,0,0,4,4,6],
  #[40,2,1,1,0,0,4,4,6],
  #[34,1,1,3,0,0,4,4,6],
  #[28,0,1,5,0,0,4,4,6],
  #[19,2,0,7,0,0,4,4,6],
  #[14,1,0,9,0,0,4,4,6],
  #[43,2,0,1,0,0,4,4,6],
  #[37,1,0,3,0,0,4,4,6],
  #[31,0,0,5,0,0,4,4,6],
  #[21,2,1,6,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 20 59 := by
  apply bounded_of_rows 10 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w60 : Array (Array ℕ) := #[#[52,0,0,0,0,0,4,4,6],
  #[43,1,1,1,0,0,4,4,6],
  #[36,2,0,3,0,0,4,4,6],
  #[32,0,0,5,0,0,4,4,6],
  #[23,1,1,6,0,0,4,4,6],
  #[17,2,0,8,0,0,4,4,6],
  #[50,1,0,0,0,0,4,4,6],
  #[41,2,1,1,0,0,4,4,6],
  #[37,0,1,3,0,0,4,4,6],
  #[31,1,0,5,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_60 : BoundedSquare 20 60 := by
  apply bounded_of_rows 10 60 w60
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

namespace ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

/-! Direct finite specializations of case (C) of the existing even
paper proof. Only the width anchors beyond its analytic threshold
are needed before the already formalized uniform size-two tail. -/

def w153 : Array (Array ℕ) := #[#[144,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6],
  #[144,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6],
  #[144,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6],
  #[144,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6],
  #[144,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_153 : BoundedSquare 20 153 := by
  apply bounded_of_rows 10 153 w153
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w154 : Array (Array ℕ) := #[#[145,0,0,0,0,0,4,4,6],
  #[92,1,1,12,0,0,4,4,6],
  #[42,2,0,25,0,0,4,4,6],
  #[94,0,1,12,0,0,4,4,6],
  #[44,1,0,25,0,0,4,4,6],
  #[93,2,0,12,0,0,4,4,6],
  #[46,0,0,25,0,0,4,4,6],
  #[95,1,0,12,0,0,4,4,6],
  #[43,2,1,24,0,0,4,4,6],
  #[98,0,0,12,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_154 : BoundedSquare 20 154 := by
  apply bounded_of_rows 10 154 w154
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w194 : Array (Array ℕ) := #[#[185,0,0,0,0,0,4,4,6],
  #[130,2,1,12,0,0,4,4,6],
  #[81,1,1,25,0,0,4,4,6],
  #[157,2,0,6,0,0,4,4,6],
  #[107,1,0,19,0,0,4,4,6],
  #[58,0,0,32,0,0,4,4,6],
  #[132,1,1,12,0,0,4,4,6],
  #[83,0,1,25,0,0,4,4,6],
  #[159,1,0,6,0,0,4,4,6],
  #[110,0,0,19,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_194 : BoundedSquare 20 194 := by
  apply bounded_of_rows 10 194 w194
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w195 : Array (Array ℕ) := #[#[186,0,0,0,0,0,4,4,6],
  #[131,2,1,12,0,0,4,4,6],
  #[82,1,1,25,0,0,4,4,6],
  #[160,1,0,6,0,0,4,4,6],
  #[110,0,0,19,0,0,4,4,6],
  #[56,2,1,31,0,0,4,4,6],
  #[134,2,0,12,0,0,4,4,6],
  #[85,1,0,25,0,0,4,4,6],
  #[161,1,1,5,0,0,4,4,6],
  #[112,0,1,18,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_195 : BoundedSquare 20 195 := by
  apply bounded_of_rows 10 195 w195
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

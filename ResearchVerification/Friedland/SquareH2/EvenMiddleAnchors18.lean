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

#print axioms square_88

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18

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

def w801 : Array (Array ℕ) := #[#[792,0,0,0,0,0,4,4,6],
  #[736,2,0,13,0,0,4,4,6],
  #[683,1,1,26,0,0,4,4,6],
  #[632,0,0,40,0,0,4,4,6],
  #[576,2,0,53,0,0,4,4,6],
  #[523,1,1,66,0,0,4,4,6],
  #[472,0,0,80,0,0,4,4,6],
  #[416,2,0,93,0,0,4,4,6],
  #[363,1,1,106,0,0,4,4,6],
  #[313,0,0,120,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_801 : BoundedSquare 20 801 := by
  apply bounded_of_rows 10 801 w801
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w802 : Array (Array ℕ) := #[#[793,0,0,0,0,0,4,4,6],
  #[737,2,0,13,0,0,4,4,6],
  #[684,1,1,26,0,0,4,4,6],
  #[633,0,0,40,0,0,4,4,6],
  #[577,2,0,53,0,0,4,4,6],
  #[524,1,1,66,0,0,4,4,6],
  #[473,0,0,80,0,0,4,4,6],
  #[417,2,0,93,0,0,4,4,6],
  #[364,1,1,106,0,0,4,4,6],
  #[314,0,0,120,0,0,4,4,6]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_802 : BoundedSquare 20 802 := by
  apply bounded_of_rows 10 802 w802
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_54

end ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w16 : Array (Array ℕ) := #[#[11,0,0,0,0,0,1,2,2],
  #[9,1,0,0,0,0,2,2,2],
  #[7,2,0,0,0,0,2,2,2],
  #[5,3,0,0,0,0,2,2,2],
  #[3,4,0,0,0,0,2,2,2],
  #[1,5,0,0,0,0,2,2,2],
  #[0,6,0,0,0,0,2,1,1],
  #[12,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_16 : BoundedSquare 16 16 := by
  apply bounded_of_rows 8 16 w16
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w17 : Array (Array ℕ) := #[#[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_17 : BoundedSquare 16 17 := by
  apply bounded_of_rows 8 17 w17
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w18 : Array (Array ℕ) := #[#[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1],
  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_18 : BoundedSquare 16 18 := by
  apply bounded_of_rows 8 18 w18
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w19 : Array (Array ℕ) := #[#[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_19 : BoundedSquare 16 19 := by
  apply bounded_of_rows 8 19 w19
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w21 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,3,4],
  #[1,0,5,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,3,4],
  #[9,2,1,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[1,0,5,0,0,0,3,3,4],
  #[5,1,3,0,0,0,3,3,4],
  #[9,2,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_21 : BoundedSquare 16 21 := by
  apply bounded_of_rows 8 21 w21
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w22 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 16 22 := by
  apply bounded_of_rows 8 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,3,4],
  #[5,1,4,0,0,0,3,2,2],
  #[12,3,0,0,0,0,2,3,4],
  #[2,1,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[5,1,4,0,0,0,3,2,2],
  #[13,3,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 16 24 := by
  apply bounded_of_rows 8 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[8,0,4,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 16 25 := by
  apply bounded_of_rows 8 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w26 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[9,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 16 26 := by
  apply bounded_of_rows 8 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 16 27 := by
  apply bounded_of_rows 8 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,3,4],
  #[12,1,3,0,0,0,3,3,4],
  #[2,2,6,0,0,0,3,2,2],
  #[19,2,0,0,0,0,2,3,4],
  #[11,0,4,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,3,4],
  #[18,1,1,0,0,0,3,3,4],
  #[8,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 16 29 := by
  apply bounded_of_rows 8 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[7,0,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[7,0,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[7,9,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 16 30 := by
  apply bounded_of_rows 8 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,2],
  #[13,7,0,0,0,0,2,3,4],
  #[11,2,4,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[13,7,0,0,0,0,2,3,4],
  #[11,2,4,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 16 33 := by
  apply bounded_of_rows 8 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[4,12,0,0,0,0,2,3,4],
  #[10,0,6,0,0,0,3,3,4],
  #[5,0,8,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[5,12,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 16 34 := by
  apply bounded_of_rows 8 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],
  #[26,1,1,0,0,0,3,3,4],
  #[21,2,2,0,0,0,3,3,4],
  #[19,0,4,0,0,0,3,3,4],
  #[14,1,5,0,0,0,3,3,4],
  #[9,2,6,0,0,0,3,3,4],
  #[7,0,8,0,0,0,3,3,4],
  #[3,1,9,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 16 37 := by
  apply bounded_of_rows 8 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,3,4],
  #[29,0,1,0,0,0,3,3,4],
  #[26,0,2,0,0,0,3,3,4],
  #[23,0,3,0,0,0,3,3,4],
  #[20,0,4,0,0,0,3,3,4],
  #[17,0,5,0,0,0,3,3,4],
  #[14,0,6,0,0,0,3,3,4],
  #[12,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 16 38 := by
  apply bounded_of_rows 8 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 16 42 := by
  apply bounded_of_rows 8 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1],
  #[37,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 16 43 := by
  apply bounded_of_rows 8 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,3,4],
  #[1,0,14,0,0,0,3,3,4],
  #[7,0,12,0,0,0,3,3,4],
  #[13,0,10,0,0,0,3,3,4],
  #[19,0,8,0,0,0,3,3,4],
  #[25,0,6,0,0,0,3,3,4],
  #[31,0,4,0,0,0,3,3,4],
  #[37,0,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 16 49 := by
  apply bounded_of_rows 8 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,4],
  #[2,0,14,0,0,0,3,3,4],
  #[7,2,11,0,0,0,3,3,4],
  #[15,1,9,0,0,0,3,3,4],
  #[23,0,7,0,0,0,3,3,4],
  #[28,2,4,0,0,0,3,3,4],
  #[36,1,2,0,0,0,3,1,1],
  #[44,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 16 50 := by
  apply bounded_of_rows 8 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,3,4],
  #[9,1,14,0,0,0,3,3,4],
  #[24,1,9,0,0,0,3,2,2],
  #[27,13,0,0,0,0,2,1,1],
  #[52,0,0,0,0,0,1,3,4],
  #[9,1,14,0,0,0,3,3,4],
  #[24,1,9,0,0,0,3,2,2],
  #[27,13,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 16 59 := by
  apply bounded_of_rows 8 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w60 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,3,4],
  #[10,1,14,0,0,0,3,3,4],
  #[27,0,9,0,0,0,3,3,4],
  #[40,2,3,0,0,0,3,3,4],
  #[0,0,18,0,0,0,3,3,4],
  #[14,2,12,0,0,0,3,3,4],
  #[31,1,7,0,0,0,3,4,6],
  #[50,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_60 : BoundedSquare 16 60 := by
  apply bounded_of_rows 8 60 w60
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w72 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,3,4],
  #[20,2,14,0,0,0,3,4,6],
  #[50,2,1,2,0,0,4,3,4],
  #[4,1,20,0,0,0,3,3,4],
  #[31,1,11,0,0,0,3,4,6],
  #[59,1,0,1,0,0,4,3,4],
  #[15,0,17,0,0,0,3,4,6],
  #[50,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_72 : BoundedSquare 16 72 := by
  apply bounded_of_rows 8 72 w72
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w73 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,4],
  #[21,2,14,0,0,0,3,4,6],
  #[53,1,1,2,0,0,4,3,4],
  #[7,0,20,0,0,0,3,3,4],
  #[33,2,10,0,0,0,3,3,4],
  #[61,1,1,0,0,0,3,3,4],
  #[19,0,16,0,0,0,3,4,6],
  #[51,2,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_73 : BoundedSquare 16 73 := by
  apply bounded_of_rows 8 73 w73
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w91 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1],
  #[84,0,0,0,0,0,1,4,6],
  #[54,0,1,7,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_91 : BoundedSquare 16 91 := by
  apply bounded_of_rows 8 91 w91
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w92 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1],
  #[85,0,0,0,0,0,1,3,4],
  #[41,0,15,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_92 : BoundedSquare 16 92 := by
  apply bounded_of_rows 8 92 w92
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w124 : Array (Array ℕ) := #[#[117,0,0,0,0,0,1,4,6],
  #[84,1,1,7,0,0,4,3,4],
  #[24,2,30,0,0,0,3,4,6],
  #[106,0,1,2,0,0,4,4,6],
  #[75,1,0,10,0,0,4,3,4],
  #[9,2,35,0,0,0,3,4,6],
  #[97,0,0,5,0,0,4,4,6],
  #[65,1,1,12,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_124 : BoundedSquare 16 124 := by
  apply bounded_of_rows 8 124 w124
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w125 : Array (Array ℕ) := #[#[118,0,0,0,0,0,1,4,6],
  #[85,1,1,7,0,0,4,4,6],
  #[55,2,0,15,0,0,4,4,6],
  #[106,2,0,2,0,0,4,4,6],
  #[78,0,0,10,0,0,4,3,4],
  #[12,1,35,0,0,0,3,4,6],
  #[97,1,1,4,0,0,4,4,6],
  #[67,2,0,12,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_125 : BoundedSquare 16 125 := by
  apply bounded_of_rows 8 125 w125
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w189 : Array (Array ℕ) := #[#[182,0,0,0,0,0,1,4,6],
  #[147,2,1,7,0,0,4,4,6],
  #[117,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,1,1],
  #[182,0,0,0,0,0,1,4,6],
  #[147,2,1,7,0,0,4,4,6],
  #[117,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_189 : BoundedSquare 16 189 := by
  apply bounded_of_rows 8 189 w189
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w190 : Array (Array ℕ) := #[#[183,0,0,0,0,0,1,4,6],
  #[148,2,1,7,0,0,4,4,6],
  #[118,1,1,15,0,0,4,4,6],
  #[88,0,1,23,0,0,4,4,6],
  #[56,2,0,31,0,0,4,4,6],
  #[150,1,1,7,0,0,4,4,6],
  #[120,0,1,15,0,0,4,4,6],
  #[88,2,0,23,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_190 : BoundedSquare 16 190 := by
  apply bounded_of_rows 8 190 w190
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w18 : Array (Array ℕ) := #[#[12,0,0,0,0,0,1,3,4],\n  #[5,1,2,0,0,0,3,1,1],\n  #[12,0,0,0,0,0,1,3,4],\n  #[5,1,2,0,0,0,3,1,1],\n  #[12,0,0,0,0,0,1,3,4],\n  #[5,1,2,0,0,0,3,1,1],\n  #[12,0,0,0,0,0,1,3,4],\n  #[5,1,2,0,0,0,3,1,1],\n  #[13,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_18 : BoundedSquare 18 18 := by
  apply bounded_of_rows 9 18 w18
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w19 : Array (Array ℕ) := #[#[13,0,0,0,0,0,1,3,4],\n  #[7,0,2,0,0,0,3,3,4],\n  #[2,0,4,0,0,0,3,1,1],\n  #[13,0,0,0,0,0,1,3,4],\n  #[7,0,2,0,0,0,3,3,4],\n  #[2,0,4,0,0,0,3,1,1],\n  #[13,0,0,0,0,0,1,3,4],\n  #[7,0,2,0,0,0,3,3,4],\n  #[3,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_19 : BoundedSquare 18 19 := by
  apply bounded_of_rows 9 19 w19
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w20 : Array (Array ℕ) := #[#[14,0,0,0,0,0,1,2,2],\n  #[4,5,0,0,0,0,2,3,4],\n  #[3,1,3,0,0,0,3,3,4],\n  #[0,0,5,0,0,0,3,2,2],\n  #[12,1,0,0,0,0,2,2,2],\n  #[2,6,0,0,0,0,2,3,4],\n  #[2,2,3,0,0,0,3,1,1],\n  #[14,0,0,0,0,0,1,2,2],\n  #[5,5,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_20 : BoundedSquare 18 20 := by
  apply bounded_of_rows 9 20 w20
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w22 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,2,2],\n  #[12,2,0,0,0,0,2,3,4],\n  #[11,1,1,0,0,0,3,3,4],\n  #[10,0,2,0,0,0,3,3,4],\n  #[6,2,2,0,0,0,3,3,4],\n  #[5,1,3,0,0,0,3,3,4],\n  #[4,0,4,0,0,0,3,3,4],\n  #[0,2,4,0,0,0,3,3,4],\n  #[1,1,5,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 18 22 := by
  apply bounded_of_rows 9 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w23 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,2,2],\n  #[15,1,0,0,0,0,2,2,2],\n  #[13,2,0,0,0,0,2,3,4],\n  #[14,0,1,0,0,0,3,3,4],\n  #[12,1,1,0,0,0,3,3,4],\n  #[10,2,1,0,0,0,3,3,4],\n  #[11,0,2,0,0,0,3,3,4],\n  #[9,1,2,0,0,0,3,3,4],\n  #[8,2,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 18 23 := by
  apply bounded_of_rows 9 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1],\n  #[18,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 18 24 := by
  apply bounded_of_rows 9 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1],\n  #[19,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 18 25 := by
  apply bounded_of_rows 9 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,4],\n  #[0,0,7,0,0,0,3,3,4],\n  #[4,1,5,0,0,0,3,3,4],\n  #[8,2,3,0,0,0,3,2,2],\n  #[9,6,0,0,0,0,2,2,2],\n  #[19,1,0,0,0,0,2,1,1],\n  #[20,0,0,0,0,0,1,3,4],\n  #[0,0,7,0,0,0,3,3,4],\n  #[5,1,5,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 18 27 := by
  apply bounded_of_rows 9 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,3,4],\n  #[1,2,6,0,0,0,3,3,4],\n  #[11,0,4,0,0,0,3,2,2],\n  #[14,4,0,0,0,0,2,3,4],\n  #[0,0,8,0,0,0,3,1,1],\n  #[22,0,0,0,0,0,1,3,4],\n  #[1,2,6,0,0,0,3,3,4],\n  #[11,0,4,0,0,0,3,2,2],\n  #[15,4,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 18 29 := by
  apply bounded_of_rows 9 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,3,4],\n  #[5,1,6,0,0,0,3,2,2],\n  #[9,8,0,0,0,0,2,1,1],\n  #[24,0,0,0,0,0,1,3,4],\n  #[5,1,6,0,0,0,3,2,2],\n  #[9,8,0,0,0,0,2,1,1],\n  #[24,0,0,0,0,0,1,3,4],\n  #[5,1,6,0,0,0,3,2,2],\n  #[9,8,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 18 31 := by
  apply bounded_of_rows 9 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,4],\n  #[8,0,6,0,0,0,3,2,2],\n  #[15,5,0,0,0,0,2,3,4],\n  #[1,2,7,0,0,0,3,2,2],\n  #[6,10,0,0,0,0,2,1,1],\n  #[25,0,0,0,0,0,1,3,4],\n  #[8,0,6,0,0,0,3,2,2],\n  #[15,5,0,0,0,0,2,3,4],\n  #[2,2,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 18 32 := by
  apply bounded_of_rows 9 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,3,4],\n  #[9,2,5,0,0,0,3,2,2],\n  #[25,1,0,0,0,0,2,3,4],\n  #[10,0,6,0,0,0,3,2,2],\n  #[23,2,0,0,0,0,2,3,4],\n  #[8,1,6,0,0,0,3,3,4],\n  #[24,0,1,0,0,0,3,3,4],\n  #[6,2,6,0,0,0,3,3,4],\n  #[23,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 18 34 := by
  apply bounded_of_rows 9 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,3,4],\n  #[12,1,5,0,0,0,3,1,1],\n  #[28,0,0,0,0,0,1,3,4],\n  #[12,1,5,0,0,0,3,1,1],\n  #[28,0,0,0,0,0,1,3,4],\n  #[12,1,5,0,0,0,3,1,1],\n  #[28,0,0,0,0,0,1,3,4],\n  #[12,1,5,0,0,0,3,1,1],\n  #[29,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 18 35 := by
  apply bounded_of_rows 9 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,2,2],\n  #[0,15,0,0,0,0,2,3,4],\n  #[1,0,10,0,0,0,3,2,2],\n  #[12,9,0,0,0,0,2,3,4],\n  #[7,0,8,0,0,0,3,2,2],\n  #[24,3,0,0,0,0,2,3,4],\n  #[13,0,6,0,0,0,3,1,1],\n  #[30,0,0,0,0,0,1,2,2],\n  #[1,15,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 18 37 := by
  apply bounded_of_rows 9 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,2],\n  #[3,14,0,0,0,0,2,3,4],\n  #[3,1,9,0,0,0,3,2,2],\n  #[21,5,0,0,0,0,2,3,4],\n  #[12,1,6,0,0,0,3,1,1],\n  #[31,0,0,0,0,0,1,2,2],\n  #[3,14,0,0,0,0,2,3,4],\n  #[3,1,9,0,0,0,3,2,2],\n  #[22,5,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 18 38 := by
  apply bounded_of_rows 9 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,6],\n  #[23,1,0,2,0,0,4,3,4],\n  #[6,2,8,0,0,0,3,1,1],\n  #[33,0,0,0,0,0,1,4,6],\n  #[23,1,0,2,0,0,4,3,4],\n  #[6,2,8,0,0,0,3,1,1],\n  #[33,0,0,0,0,0,1,4,6],\n  #[23,1,0,2,0,0,4,3,4],\n  #[6,2,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 18 40 := by
  apply bounded_of_rows 9 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,2,2],\n  #[10,12,0,0,0,0,2,3,4],\n  #[11,0,8,0,0,0,3,1,1],\n  #[34,0,0,0,0,0,1,2,2],\n  #[10,12,0,0,0,0,2,3,4],\n  #[11,0,8,0,0,0,3,1,1],\n  #[34,0,0,0,0,0,1,2,2],\n  #[10,12,0,0,0,0,2,3,4],\n  #[11,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 18 41 := by
  apply bounded_of_rows 9 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],\n  #[31,0,1,1,0,0,4,4,6],\n  #[26,0,0,3,0,0,4,4,6],\n  #[19,0,1,4,0,0,4,3,4],\n  #[3,0,12,0,0,0,3,2,2],\n  #[36,1,0,0,0,0,2,4,6],\n  #[29,1,1,1,0,0,4,4,6],\n  #[24,1,0,3,0,0,4,4,6],\n  #[18,1,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 18 45 := by
  apply bounded_of_rows 9 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,2,2],\n  #[23,8,0,0,0,0,2,2,2],\n  #[7,16,0,0,0,0,2,3,4],\n  #[15,0,8,0,0,0,3,3,4],\n  #[6,2,10,0,0,0,3,1,1],\n  #[39,0,0,0,0,0,1,2,2],\n  #[23,8,0,0,0,0,2,2,2],\n  #[7,16,0,0,0,0,2,3,4],\n  #[16,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 18 46 := by
  apply bounded_of_rows 9 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,4],\n  #[36,2,1,0,0,0,3,4,6],\n  #[34,1,1,1,0,0,4,4,6],\n  #[32,0,1,2,0,0,4,4,6],\n  #[27,2,0,3,0,0,4,4,6],\n  #[25,1,0,4,0,0,4,4,6],\n  #[23,0,0,5,0,0,4,4,6],\n  #[16,2,1,5,0,0,4,4,6],\n  #[15,1,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 18 50 := by
  apply bounded_of_rows 9 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,3,4],\n  #[39,1,1,0,0,0,3,4,6],\n  #[36,2,0,1,0,0,4,4,6],\n  #[36,0,0,2,0,0,4,4,6],\n  #[31,1,1,2,0,0,4,4,6],\n  #[28,2,0,3,0,0,4,4,6],\n  #[28,0,0,4,0,0,4,4,6],\n  #[23,1,1,4,0,0,4,4,6],\n  #[21,2,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 18 51 := by
  apply bounded_of_rows 9 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w56 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1],\n  #[49,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 18 56 := by
  apply bounded_of_rows 9 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,4,6],\n  #[12,1,0,9,0,0,4,4,6],\n  #[14,0,0,9,0,0,4,4,6],\n  #[11,2,1,8,0,0,4,4,6],\n  #[13,1,1,8,0,0,4,4,6],\n  #[15,0,1,8,0,0,4,4,6],\n  #[14,2,0,8,0,0,4,4,6],\n  #[16,1,0,8,0,0,4,4,6],\n  #[19,0,0,8,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 18 57 := by
  apply bounded_of_rows 9 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w64 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,6],\n  #[17,2,0,9,0,0,4,4,6],\n  #[23,1,0,8,0,0,4,4,6],\n  #[29,0,0,7,0,0,4,4,6],\n  #[30,2,1,5,0,0,4,4,6],\n  #[36,1,1,4,0,0,4,4,6],\n  #[42,0,1,3,0,0,4,4,6],\n  #[45,2,0,2,0,0,4,4,6],\n  #[51,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_64 : BoundedSquare 18 64 := by
  apply bounded_of_rows 9 64 w64
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w65 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,4,6],\n  #[18,2,0,9,0,0,4,4,6],\n  #[26,0,0,8,0,0,4,4,6],\n  #[29,1,1,6,0,0,4,4,6],\n  #[34,2,0,5,0,0,4,4,6],\n  #[42,0,0,4,0,0,4,4,6],\n  #[45,1,1,2,0,0,4,4,6],\n  #[50,2,0,1,0,0,4,1,1],\n  #[58,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_65 : BoundedSquare 18 65 := by
  apply bounded_of_rows 9 65 w65
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w75 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,4,6],\n  #[29,0,1,9,0,0,4,4,6],\n  #[39,1,1,6,0,0,4,4,6],\n  #[49,2,1,3,0,0,4,4,6],\n  #[63,0,0,1,0,0,4,4,6],\n  #[25,0,1,10,0,0,4,4,6],\n  #[35,1,1,7,0,0,4,4,6],\n  #[45,2,1,4,0,0,4,4,6],\n  #[60,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_75 : BoundedSquare 18 75 := by
  apply bounded_of_rows 9 75 w75
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w76 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,4,6],\n  #[30,0,1,9,0,0,4,4,6],\n  #[42,0,1,6,0,0,4,4,6],\n  #[54,0,1,3,0,0,4,3,4],\n  #[65,0,1,0,0,0,3,4,6],\n  #[29,0,0,10,0,0,4,4,6],\n  #[41,0,0,7,0,0,4,4,6],\n  #[53,0,0,4,0,0,4,4,6],\n  #[65,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_76 : BoundedSquare 18 76 := by
  apply bounded_of_rows 9 76 w76
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_18

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18

import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w28 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],\n  #[16,0,1,0,0,0,3,4,6],\n  #[15,0,0,1,0,0,4,4,6],\n  #[12,0,1,1,0,0,4,4,6],\n  #[11,0,0,2,0,0,4,4,6],\n  #[8,0,1,2,0,0,4,4,6],\n  #[7,0,0,3,0,0,4,4,6],\n  #[4,0,1,3,0,0,4,4,6],\n  #[4,0,0,4,0,0,4,1,1],\n  #[19,0,0,0,0,0,1,3,4],\n  #[16,0,1,0,0,0,3,4,6],\n  #[15,0,0,1,0,0,4,4,6],\n  #[12,0,1,1,0,0,4,4,6],\n  #[12,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 28 28 := by
  apply bounded_of_rows 14 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[20,0,0,0,0,0,1,1,1],\n  #[21,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 28 29 := by
  apply bounded_of_rows 14 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,4,6],\n  #[1,2,0,4,0,0,4,4,6],\n  #[2,2,1,3,0,0,4,4,6],\n  #[5,2,0,3,0,0,4,4,6],\n  #[6,2,1,2,0,0,4,4,6],\n  #[9,2,0,2,0,0,4,5,8],\n  #[14,1,0,0,1,0,5,4,6],\n  #[13,2,0,1,0,0,4,3,4],\n  #[14,2,1,0,0,0,3,2,2],\n  #[16,2,0,0,0,0,2,4,6],\n  #[0,1,1,4,0,0,4,4,6],\n  #[3,1,0,4,0,0,4,4,6],\n  #[4,1,1,3,0,0,4,4,6],\n  #[9,1,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 28 30 := by
  apply bounded_of_rows 14 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],\n  #[4,1,0,4,0,0,4,5,8],\n  #[12,0,0,0,2,0,5,4,6],\n  #[11,0,1,2,0,0,4,5,8],\n  #[17,0,0,0,1,0,5,3,4],\n  #[15,2,1,0,0,0,3,1,1],\n  #[21,0,0,0,0,0,1,4,6],\n  #[4,1,0,4,0,0,4,5,8],\n  #[12,0,0,0,2,0,5,4,6],\n  #[11,0,1,2,0,0,4,5,8],\n  #[17,0,0,0,1,0,5,3,4],\n  #[15,2,1,0,0,0,3,1,1],\n  #[21,0,0,0,0,0,1,4,6],\n  #[5,1,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 28 31 := by
  apply bounded_of_rows 14 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],\n  #[4,2,1,3,0,0,4,4,6],\n  #[12,0,1,2,0,0,4,4,6],\n  #[16,1,0,1,0,0,4,4,6],\n  #[3,0,0,5,0,0,4,5,8],\n  #[10,0,0,2,1,0,5,5,8],\n  #[13,1,1,0,1,0,5,4,6],\n  #[18,0,0,1,0,0,4,4,6],\n  #[0,2,1,4,0,0,4,5,8],\n  #[11,1,0,0,2,0,5,5,8],\n  #[15,0,1,0,1,0,5,3,4],\n  #[15,2,1,0,0,0,3,4,6],\n  #[2,1,1,4,0,0,4,5,8],\n  #[14,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 28 32 := by
  apply bounded_of_rows 14 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,5,8],\n  #[12,1,0,0,2,0,5,5,8],\n  #[18,0,0,0,1,0,5,4,6],\n  #[2,1,0,5,0,0,4,5,8],\n  #[14,0,0,0,2,0,5,4,6],\n  #[16,0,1,1,0,0,4,4,6],\n  #[4,0,0,5,0,0,4,5,8],\n  #[12,0,1,1,1,0,5,4,6],\n  #[15,2,0,1,0,0,4,4,6],\n  #[1,2,1,4,0,0,4,4,6],\n  #[12,0,0,3,0,0,4,4,6],\n  #[17,1,0,1,0,0,4,4,6],\n  #[3,1,1,4,0,0,4,5,8],\n  #[14,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 28 33 := by
  apply bounded_of_rows 14 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,5,8],\n  #[13,0,1,1,1,0,5,3,4],\n  #[17,2,1,0,0,0,3,5,8],\n  #[10,1,1,0,2,0,5,5,8],\n  #[19,0,0,0,1,0,5,5,8],\n  #[8,0,1,1,2,0,5,4,6],\n  #[14,0,1,2,0,0,4,2,2],\n  #[22,1,0,0,0,0,2,5,8],\n  #[15,0,0,0,2,0,5,4,6],\n  #[20,0,0,1,0,0,4,5,8],\n  #[9,0,1,2,1,0,5,5,8],\n  #[17,1,0,0,1,0,5,5,8],\n  #[10,0,0,0,3,0,5,5,8],\n  #[17,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 28 34 := by
  apply bounded_of_rows 14 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[15,1,0,1,1,0,5,1,1],\n  #[25,0,0,0,0,0,1,5,8],\n  #[16,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 28 35 := by
  apply bounded_of_rows 14 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],\n  #[15,0,1,2,0,0,4,5,8],\n  #[12,0,0,0,3,0,5,5,8],\n  #[21,0,0,0,1,0,5,5,8],\n  #[11,0,1,2,1,0,5,3,4],\n  #[19,2,1,0,0,0,3,5,8],\n  #[17,0,0,0,2,0,5,1,1],\n  #[26,0,0,0,0,0,1,4,6],\n  #[15,0,1,2,0,0,4,5,8],\n  #[12,0,0,0,3,0,5,5,8],\n  #[21,0,0,0,1,0,5,5,8],\n  #[11,0,1,2,1,0,5,3,4],\n  #[19,2,1,0,0,0,3,5,8],\n  #[18,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 28 36 := by
  apply bounded_of_rows 14 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],\n  #[19,0,1,0,1,0,5,5,8],\n  #[14,0,0,1,2,0,5,3,4],\n  #[24,0,1,0,0,0,3,5,8],\n  #[18,0,0,1,1,0,5,5,8],\n  #[11,0,1,1,2,0,5,4,6],\n  #[23,0,0,1,0,0,4,5,8],\n  #[15,0,1,1,1,0,5,5,8],\n  #[10,0,0,2,2,0,5,4,6],\n  #[20,0,1,1,0,0,4,5,8],\n  #[14,0,0,2,1,0,5,5,8],\n  #[7,0,1,2,2,0,5,4,6],\n  #[19,0,0,2,0,0,4,5,8],\n  #[13,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 28 37 := by
  apply bounded_of_rows 14 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,8],\n  #[21,1,0,0,1,0,5,5,8],\n  #[15,0,0,2,1,0,5,5,8],\n  #[11,0,1,0,3,0,5,4,6],\n  #[22,1,0,1,0,0,4,4,6],\n  #[16,0,0,3,0,0,4,5,8],\n  #[12,0,1,1,2,0,5,3,4],\n  #[25,0,1,0,0,0,3,5,8],\n  #[18,1,1,0,1,0,5,5,8],\n  #[12,0,1,2,1,0,5,5,8],\n  #[10,0,0,1,3,0,5,5,8],\n  #[23,0,0,0,1,0,5,5,8],\n  #[16,1,0,0,2,0,5,5,8],\n  #[12,0,0,2,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 28 38 := by
  apply bounded_of_rows 14 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],\n  #[22,0,1,1,0,0,4,4,6],\n  #[17,0,0,3,0,0,4,5,8],\n  #[13,1,0,1,2,0,5,5,8],\n  #[11,0,0,1,3,0,5,4,6],\n  #[23,1,0,1,0,0,4,5,8],\n  #[20,0,0,1,1,0,5,5,8],\n  #[13,0,1,2,1,0,5,5,8],\n  #[10,1,1,0,3,0,5,3,4],\n  #[22,2,1,0,0,0,3,5,8],\n  #[19,1,1,0,1,0,5,5,8],\n  #[16,0,1,0,2,0,5,5,8],\n  #[12,0,0,2,2,0,5,3,4],\n  #[27,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 28 39 := by
  apply bounded_of_rows 14 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,4,6],\n  #[24,1,0,1,0,0,4,5,8],\n  #[20,1,1,0,1,0,5,5,8],\n  #[18,1,0,0,2,0,5,5,8],\n  #[13,0,0,3,1,0,5,5,8],\n  #[10,0,1,2,2,0,5,3,4],\n  #[27,0,1,0,0,0,3,5,8],\n  #[25,0,0,0,1,0,5,5,8],\n  #[19,1,0,1,1,0,5,5,8],\n  #[15,1,1,0,2,0,5,5,8],\n  #[13,1,0,0,3,0,5,5,8],\n  #[9,0,0,3,2,0,5,4,6],\n  #[26,0,0,1,0,0,4,5,8],\n  #[23,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 28 40 := by
  apply bounded_of_rows 14 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],\n  #[24,2,1,0,0,0,3,5,8],\n  #[26,0,0,0,1,0,5,4,6],\n  #[20,0,1,2,0,0,4,5,8],\n  #[21,0,0,0,2,0,5,5,8],\n  #[15,0,1,2,1,0,5,5,8],\n  #[16,0,0,0,3,0,5,5,8],\n  #[11,0,1,2,2,0,5,1,1],\n  #[31,0,0,0,0,0,1,3,4],\n  #[24,2,1,0,0,0,3,5,8],\n  #[26,0,0,0,1,0,5,4,6],\n  #[20,0,1,2,0,0,4,5,8],\n  #[21,0,0,0,2,0,5,5,8],\n  #[16,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 28 41 := by
  apply bounded_of_rows 14 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,2,2],\n  #[28,2,0,0,0,0,2,3,4],\n  #[27,1,1,0,0,0,3,4,6],\n  #[28,0,0,1,0,0,4,4,6],\n  #[24,2,0,1,0,0,4,5,8],\n  #[27,0,0,0,1,0,5,4,6],\n  #[24,0,0,2,0,0,4,5,8],\n  #[22,1,1,0,1,0,5,5,8],\n  #[23,0,0,1,1,0,5,4,6],\n  #[20,0,0,3,0,0,4,5,8],\n  #[22,0,0,0,2,0,5,5,8],\n  #[19,0,0,2,1,0,5,5,8],\n  #[17,1,1,0,2,0,5,5,8],\n  #[20,0,0,1,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 28 42 := by
  apply bounded_of_rows 14 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[33,0,0,0,0,0,1,1,1],\n  #[34,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 28 43 := by
  apply bounded_of_rows 14 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],\n  #[12,1,0,0,4,0,5,5,8],\n  #[12,0,1,1,3,0,5,5,8],\n  #[13,1,0,1,3,0,5,5,8],\n  #[13,0,1,2,2,0,5,5,8],\n  #[16,0,1,0,3,0,5,5,8],\n  #[17,1,0,0,3,0,5,5,8],\n  #[17,0,1,1,2,0,5,5,8],\n  #[18,1,0,1,2,0,5,5,8],\n  #[18,0,1,2,1,0,5,5,8],\n  #[21,0,1,0,2,0,5,5,8],\n  #[22,1,0,0,2,0,5,5,8],\n  #[22,0,1,1,1,0,5,5,8],\n  #[24,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 28 44 := by
  apply bounded_of_rows 14 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],\n  #[15,0,0,0,4,0,5,5,8],\n  #[16,0,0,1,3,0,5,5,8],\n  #[17,0,0,2,2,0,5,5,8],\n  #[18,0,0,3,1,0,5,5,8],\n  #[20,1,1,0,2,0,5,5,8],\n  #[25,0,0,0,2,0,5,5,8],\n  #[26,0,0,1,1,0,5,4,6],\n  #[27,0,0,2,0,0,4,4,6],\n  #[27,2,0,1,0,0,4,3,4],\n  #[30,1,1,0,0,0,3,1,1],\n  #[34,0,0,0,0,0,1,5,8],\n  #[15,0,0,0,4,0,5,5,8],\n  #[17,0,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 28 45 := by
  apply bounded_of_rows 14 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,5,8],\n  #[14,0,0,3,2,0,5,5,8],\n  #[19,1,0,0,3,0,5,5,8],\n  #[21,1,1,0,2,0,5,5,8],\n  #[25,1,0,1,1,0,5,5,8],\n  #[31,0,0,0,1,0,5,3,4],\n  #[32,0,1,0,0,0,3,5,8],\n  #[14,1,0,0,4,0,5,5,8],\n  #[16,1,1,0,3,0,5,5,8],\n  #[20,1,0,1,2,0,5,5,8],\n  #[26,0,0,0,2,0,5,5,8],\n  #[28,0,1,0,1,0,5,4,6],\n  #[31,0,0,1,0,0,4,5,8],\n  #[13,1,1,0,4,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 28 46 := by
  apply bounded_of_rows 14 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,8],\n  #[16,1,0,1,3,0,5,5,8],\n  #[20,0,0,3,1,0,5,5,8],\n  #[25,0,1,1,1,0,5,5,8],\n  #[32,0,0,0,1,0,5,2,2],\n  #[34,1,0,0,0,0,2,5,8],\n  #[15,0,0,3,2,0,5,5,8],\n  #[20,0,1,1,2,0,5,5,8],\n  #[27,0,0,0,2,0,5,5,8],\n  #[30,1,0,0,1,0,5,2,2],\n  #[32,2,0,0,0,0,2,5,8],\n  #[15,0,1,1,3,0,5,5,8],\n  #[22,0,0,0,3,0,5,5,8],\n  #[26,1,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 28 47 := by
  apply bounded_of_rows 14 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,5,8],\n  #[19,0,0,1,3,0,5,5,8],\n  #[22,0,1,2,1,0,5,5,8],\n  #[28,1,1,0,1,0,5,3,4],\n  #[34,0,1,0,0,0,3,5,8],\n  #[16,0,1,1,3,0,5,5,8],\n  #[21,0,0,3,1,0,5,5,8],\n  #[27,1,0,1,1,0,5,4,6],\n  #[33,0,0,1,0,0,4,5,8],\n  #[15,0,0,2,3,0,5,5,8],\n  #[21,1,0,0,3,0,5,5,8],\n  #[28,0,0,0,2,0,5,4,6],\n  #[30,0,1,1,0,0,4,5,8],\n  #[13,0,1,2,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 28 48 := by
  apply bounded_of_rows 14 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,8],\n  #[19,1,1,0,3,0,5,5,8],\n  #[29,0,0,0,2,0,5,4,6],\n  #[34,0,0,1,0,0,4,5,8],\n  #[19,0,0,0,4,0,5,5,8],\n  #[25,0,0,1,2,0,5,4,6],\n  #[30,0,0,2,0,0,4,5,8],\n  #[15,0,0,1,4,0,5,5,8],\n  #[21,0,0,2,2,0,5,4,6],\n  #[27,0,0,3,0,0,4,3,4],\n  #[33,1,1,0,0,0,3,5,8],\n  #[17,0,0,3,2,0,5,5,8],\n  #[24,1,1,0,2,0,5,5,8],\n  #[35,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 28 49 := by
  apply bounded_of_rows 14 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,8],\n  #[22,0,1,0,3,0,5,5,8],\n  #[29,1,0,1,1,0,5,2,2],\n  #[37,1,0,0,0,0,2,5,8],\n  #[20,1,1,0,3,0,5,4,6],\n  #[28,0,0,3,0,0,4,2,2],\n  #[35,2,0,0,0,0,2,5,8],\n  #[19,0,1,2,2,0,5,5,8],\n  #[28,0,1,1,1,0,5,3,4],\n  #[36,0,1,0,0,0,3,5,8],\n  #[21,0,0,1,3,0,5,5,8],\n  #[30,0,0,0,2,0,5,3,4],\n  #[34,1,1,0,0,0,3,5,8],\n  #[20,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 28 50 := by
  apply bounded_of_rows 14 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,8],\n  #[23,0,0,2,2,0,5,5,8],\n  #[30,1,1,0,1,0,5,5,8],\n  #[17,0,0,1,4,0,5,5,8],\n  #[24,0,0,3,1,0,5,5,8],\n  #[35,0,0,0,1,0,5,5,8],\n  #[18,0,0,2,3,0,5,5,8],\n  #[26,1,1,0,2,0,5,4,6],\n  #[36,0,0,1,0,0,4,5,8],\n  #[19,0,0,3,2,0,5,5,8],\n  #[31,0,0,0,2,0,5,2,2],\n  #[36,2,0,0,0,0,2,5,8],\n  #[21,1,1,0,3,0,5,5,8],\n  #[32,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 28 51 := by
  apply bounded_of_rows 14 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w52 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],\n  #[27,0,0,0,3,0,5,4,6],\n  #[34,0,1,1,0,0,4,5,8],\n  #[20,0,1,1,3,0,5,4,6],\n  #[29,0,0,3,0,0,4,5,8],\n  #[15,0,0,3,3,0,5,5,8],\n  #[26,1,0,1,2,0,5,4,6],\n  #[37,0,0,1,0,0,4,5,8],\n  #[23,0,0,1,3,0,5,4,6],\n  #[30,0,1,2,0,0,4,5,8],\n  #[16,0,1,2,3,0,5,5,8],\n  #[27,1,1,0,2,0,5,3,4],\n  #[38,0,1,0,0,0,3,5,8],\n  #[25,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 28 52 := by
  apply bounded_of_rows 14 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],\n  #[26,0,1,1,2,0,5,4,6],\n  #[38,0,0,1,0,0,4,5,8],\n  #[22,0,1,2,2,0,5,4,6],\n  #[34,0,0,2,0,0,4,5,8],\n  #[21,1,0,0,4,0,5,4,6],\n  #[30,0,0,3,0,0,4,5,8],\n  #[17,1,0,1,4,0,5,5,8],\n  #[28,1,1,0,2,0,5,2,2],\n  #[40,1,0,0,0,0,2,5,8],\n  #[28,0,0,0,3,0,5,4,6],\n  #[36,1,0,1,0,0,4,5,8],\n  #[24,0,0,1,3,0,5,5,8],\n  #[35,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 28 53 := by
  apply bounded_of_rows 14 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,5,8],\n  #[28,1,0,1,2,0,5,2,2],\n  #[41,1,0,0,0,0,2,5,8],\n  #[27,0,0,3,1,0,5,2,2],\n  #[39,2,0,0,0,0,2,5,8],\n  #[27,0,1,1,2,0,5,3,4],\n  #[40,0,1,0,0,0,3,5,8],\n  #[29,0,0,0,3,0,5,3,4],\n  #[38,1,1,0,0,0,3,5,8],\n  #[27,1,0,0,3,0,5,3,4],\n  #[36,2,1,0,0,0,3,5,8],\n  #[26,0,0,2,2,0,5,4,6],\n  #[39,0,0,1,0,0,4,5,8],\n  #[27,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 28 54 := by
  apply bounded_of_rows 14 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,5,8],\n  #[30,0,0,1,2,0,5,5,8],\n  #[17,0,0,2,4,0,5,5,8],\n  #[29,1,1,0,2,0,5,5,8],\n  #[20,0,0,0,5,0,5,5,8],\n  #[31,0,0,2,1,0,5,5,8],\n  #[18,0,0,3,3,0,5,5,8],\n  #[34,0,0,0,2,0,5,5,8],\n  #[21,0,0,1,4,0,5,4,6],\n  #[32,0,0,3,0,0,4,5,8],\n  #[20,1,1,0,4,0,5,5,8],\n  #[35,0,0,1,1,0,5,5,8],\n  #[22,0,0,2,3,0,5,5,8],\n  #[35,1,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 28 55 := by
  apply bounded_of_rows 14 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_28

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

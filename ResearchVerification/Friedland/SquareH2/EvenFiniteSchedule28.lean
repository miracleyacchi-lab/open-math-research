import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w28 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[11,0,0,2,0,0,4,4,6],
  #[8,0,1,2,0,0,4,4,6],
  #[7,0,0,3,0,0,4,4,6],
  #[4,0,1,3,0,0,4,4,6],
  #[4,0,0,4,0,0,4,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[12,0,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 28 28 := by
  apply bounded_of_rows 14 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 28 29 := by
  apply bounded_of_rows 14 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,4,6],
  #[1,2,0,4,0,0,4,4,6],
  #[2,2,1,3,0,0,4,4,6],
  #[5,2,0,3,0,0,4,4,6],
  #[6,2,1,2,0,0,4,4,6],
  #[9,2,0,2,0,0,4,5,8],
  #[14,1,0,0,1,0,5,4,6],
  #[13,2,0,1,0,0,4,3,4],
  #[14,2,1,0,0,0,3,2,2],
  #[16,2,0,0,0,0,2,4,6],
  #[0,1,1,4,0,0,4,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[4,1,1,3,0,0,4,4,6],
  #[9,1,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 28 30 := by
  apply bounded_of_rows 14 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],
  #[4,1,0,4,0,0,4,5,8],
  #[12,0,0,0,2,0,5,4,6],
  #[11,0,1,2,0,0,4,5,8],
  #[17,0,0,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,4,6],
  #[4,1,0,4,0,0,4,5,8],
  #[12,0,0,0,2,0,5,4,6],
  #[11,0,1,2,0,0,4,5,8],
  #[17,0,0,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,4,6],
  #[5,1,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 28 31 := by
  apply bounded_of_rows 14 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],
  #[4,2,1,3,0,0,4,4,6],
  #[12,0,1,2,0,0,4,4,6],
  #[16,1,0,1,0,0,4,4,6],
  #[3,0,0,5,0,0,4,5,8],
  #[10,0,0,2,1,0,5,5,8],
  #[13,1,1,0,1,0,5,4,6],
  #[18,0,0,1,0,0,4,4,6],
  #[0,2,1,4,0,0,4,5,8],
  #[11,1,0,0,2,0,5,5,8],
  #[15,0,1,0,1,0,5,3,4],
  #[15,2,1,0,0,0,3,4,6],
  #[2,1,1,4,0,0,4,5,8],
  #[14,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 28 32 := by
  apply bounded_of_rows 14 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,5,8],
  #[12,1,0,0,2,0,5,5,8],
  #[18,0,0,0,1,0,5,4,6],
  #[2,1,0,5,0,0,4,5,8],
  #[14,0,0,0,2,0,5,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[4,0,0,5,0,0,4,5,8],
  #[12,0,1,1,1,0,5,4,6],
  #[15,2,0,1,0,0,4,4,6],
  #[1,2,1,4,0,0,4,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[17,1,0,1,0,0,4,4,6],
  #[3,1,1,4,0,0,4,5,8],
  #[14,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 28 33 := by
  apply bounded_of_rows 14 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,5,8],
  #[13,0,1,1,1,0,5,3,4],
  #[17,2,1,0,0,0,3,5,8],
  #[10,1,1,0,2,0,5,5,8],
  #[19,0,0,0,1,0,5,5,8],
  #[8,0,1,1,2,0,5,4,6],
  #[14,0,1,2,0,0,4,2,2],
  #[22,1,0,0,0,0,2,5,8],
  #[15,0,0,0,2,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[17,1,0,0,1,0,5,5,8],
  #[10,0,0,0,3,0,5,5,8],
  #[17,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 28 34 := by
  apply bounded_of_rows 14 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[15,1,0,1,1,0,5,1,1],
  #[25,0,0,0,0,0,1,5,8],
  #[16,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 28 35 := by
  apply bounded_of_rows 14 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[11,0,1,2,1,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[17,0,0,0,2,0,5,1,1],
  #[26,0,0,0,0,0,1,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[11,0,1,2,1,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[18,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 28 36 := by
  apply bounded_of_rows 14 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],
  #[19,0,1,0,1,0,5,5,8],
  #[14,0,0,1,2,0,5,3,4],
  #[24,0,1,0,0,0,3,5,8],
  #[18,0,0,1,1,0,5,5,8],
  #[11,0,1,1,2,0,5,4,6],
  #[23,0,0,1,0,0,4,5,8],
  #[15,0,1,1,1,0,5,5,8],
  #[10,0,0,2,2,0,5,4,6],
  #[20,0,1,1,0,0,4,5,8],
  #[14,0,0,2,1,0,5,5,8],
  #[7,0,1,2,2,0,5,4,6],
  #[19,0,0,2,0,0,4,5,8],
  #[13,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 28 37 := by
  apply bounded_of_rows 14 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,8],
  #[21,1,0,0,1,0,5,5,8],
  #[15,0,0,2,1,0,5,5,8],
  #[11,0,1,0,3,0,5,4,6],
  #[22,1,0,1,0,0,4,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[12,0,1,1,2,0,5,3,4],
  #[25,0,1,0,0,0,3,5,8],
  #[18,1,1,0,1,0,5,5,8],
  #[12,0,1,2,1,0,5,5,8],
  #[10,0,0,1,3,0,5,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[16,1,0,0,2,0,5,5,8],
  #[12,0,0,2,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 28 38 := by
  apply bounded_of_rows 14 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[22,0,1,1,0,0,4,4,6],
  #[17,0,0,3,0,0,4,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[11,0,0,1,3,0,5,4,6],
  #[23,1,0,1,0,0,4,5,8],
  #[20,0,0,1,1,0,5,5,8],
  #[13,0,1,2,1,0,5,5,8],
  #[10,1,1,0,3,0,5,3,4],
  #[22,2,1,0,0,0,3,5,8],
  #[19,1,1,0,1,0,5,5,8],
  #[16,0,1,0,2,0,5,5,8],
  #[12,0,0,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 28 39 := by
  apply bounded_of_rows 14 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,4,6],
  #[24,1,0,1,0,0,4,5,8],
  #[20,1,1,0,1,0,5,5,8],
  #[18,1,0,0,2,0,5,5,8],
  #[13,0,0,3,1,0,5,5,8],
  #[10,0,1,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[19,1,0,1,1,0,5,5,8],
  #[15,1,1,0,2,0,5,5,8],
  #[13,1,0,0,3,0,5,5,8],
  #[9,0,0,3,2,0,5,4,6],
  #[26,0,0,1,0,0,4,5,8],
  #[23,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 28 40 := by
  apply bounded_of_rows 14 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],
  #[24,2,1,0,0,0,3,5,8],
  #[26,0,0,0,1,0,5,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[15,0,1,2,1,0,5,5,8],
  #[16,0,0,0,3,0,5,5,8],
  #[11,0,1,2,2,0,5,1,1],
  #[31,0,0,0,0,0,1,3,4],
  #[24,2,1,0,0,0,3,5,8],
  #[26,0,0,0,1,0,5,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[16,0,1,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 28 41 := by
  apply bounded_of_rows 14 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,2,2],
  #[28,2,0,0,0,0,2,3,4],
  #[27,1,1,0,0,0,3,4,6],
  #[28,0,0,1,0,0,4,4,6],
  #[24,2,0,1,0,0,4,5,8],
  #[27,0,0,0,1,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[22,1,1,0,1,0,5,5,8],
  #[23,0,0,1,1,0,5,4,6],
  #[20,0,0,3,0,0,4,5,8],
  #[22,0,0,0,2,0,5,5,8],
  #[19,0,0,2,1,0,5,5,8],
  #[17,1,1,0,2,0,5,5,8],
  #[20,0,0,1,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 28 42 := by
  apply bounded_of_rows 14 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1],
  #[34,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 28 43 := by
  apply bounded_of_rows 14 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[12,1,0,0,4,0,5,5,8],
  #[12,0,1,1,3,0,5,5,8],
  #[13,1,0,1,3,0,5,5,8],
  #[13,0,1,2,2,0,5,5,8],
  #[16,0,1,0,3,0,5,5,8],
  #[17,1,0,0,3,0,5,5,8],
  #[17,0,1,1,2,0,5,5,8],
  #[18,1,0,1,2,0,5,5,8],
  #[18,0,1,2,1,0,5,5,8],
  #[21,0,1,0,2,0,5,5,8],
  #[22,1,0,0,2,0,5,5,8],
  #[22,0,1,1,1,0,5,5,8],
  #[24,1,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 28 44 := by
  apply bounded_of_rows 14 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[15,0,0,0,4,0,5,5,8],
  #[16,0,0,1,3,0,5,5,8],
  #[17,0,0,2,2,0,5,5,8],
  #[18,0,0,3,1,0,5,5,8],
  #[20,1,1,0,2,0,5,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[26,0,0,1,1,0,5,4,6],
  #[27,0,0,2,0,0,4,4,6],
  #[27,2,0,1,0,0,4,3,4],
  #[30,1,1,0,0,0,3,1,1],
  #[34,0,0,0,0,0,1,5,8],
  #[15,0,0,0,4,0,5,5,8],
  #[17,0,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 28 45 := by
  apply bounded_of_rows 14 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,5,8],
  #[14,0,0,3,2,0,5,5,8],
  #[19,1,0,0,3,0,5,5,8],
  #[21,1,1,0,2,0,5,5,8],
  #[25,1,0,1,1,0,5,5,8],
  #[31,0,0,0,1,0,5,3,4],
  #[32,0,1,0,0,0,3,5,8],
  #[14,1,0,0,4,0,5,5,8],
  #[16,1,1,0,3,0,5,5,8],
  #[20,1,0,1,2,0,5,5,8],
  #[26,0,0,0,2,0,5,5,8],
  #[28,0,1,0,1,0,5,4,6],
  #[31,0,0,1,0,0,4,5,8],
  #[13,1,1,0,4,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 28 46 := by
  apply bounded_of_rows 14 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,8],
  #[16,1,0,1,3,0,5,5,8],
  #[20,0,0,3,1,0,5,5,8],
  #[25,0,1,1,1,0,5,5,8],
  #[32,0,0,0,1,0,5,2,2],
  #[34,1,0,0,0,0,2,5,8],
  #[15,0,0,3,2,0,5,5,8],
  #[20,0,1,1,2,0,5,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[30,1,0,0,1,0,5,2,2],
  #[32,2,0,0,0,0,2,5,8],
  #[15,0,1,1,3,0,5,5,8],
  #[22,0,0,0,3,0,5,5,8],
  #[26,1,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 28 47 := by
  apply bounded_of_rows 14 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,5,8],
  #[19,0,0,1,3,0,5,5,8],
  #[22,0,1,2,1,0,5,5,8],
  #[28,1,1,0,1,0,5,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[16,0,1,1,3,0,5,5,8],
  #[21,0,0,3,1,0,5,5,8],
  #[27,1,0,1,1,0,5,4,6],
  #[33,0,0,1,0,0,4,5,8],
  #[15,0,0,2,3,0,5,5,8],
  #[21,1,0,0,3,0,5,5,8],
  #[28,0,0,0,2,0,5,4,6],
  #[30,0,1,1,0,0,4,5,8],
  #[13,0,1,2,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 28 48 := by
  apply bounded_of_rows 14 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,8],
  #[19,1,1,0,3,0,5,5,8],
  #[29,0,0,0,2,0,5,4,6],
  #[34,0,0,1,0,0,4,5,8],
  #[19,0,0,0,4,0,5,5,8],
  #[25,0,0,1,2,0,5,4,6],
  #[30,0,0,2,0,0,4,5,8],
  #[15,0,0,1,4,0,5,5,8],
  #[21,0,0,2,2,0,5,4,6],
  #[27,0,0,3,0,0,4,3,4],
  #[33,1,1,0,0,0,3,5,8],
  #[17,0,0,3,2,0,5,5,8],
  #[24,1,1,0,2,0,5,5,8],
  #[35,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 28 49 := by
  apply bounded_of_rows 14 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,8],
  #[22,0,1,0,3,0,5,5,8],
  #[29,1,0,1,1,0,5,2,2],
  #[37,1,0,0,0,0,2,5,8],
  #[20,1,1,0,3,0,5,4,6],
  #[28,0,0,3,0,0,4,2,2],
  #[35,2,0,0,0,0,2,5,8],
  #[19,0,1,2,2,0,5,5,8],
  #[28,0,1,1,1,0,5,3,4],
  #[36,0,1,0,0,0,3,5,8],
  #[21,0,0,1,3,0,5,5,8],
  #[30,0,0,0,2,0,5,3,4],
  #[34,1,1,0,0,0,3,5,8],
  #[20,1,0,1,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 28 50 := by
  apply bounded_of_rows 14 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,8],
  #[23,0,0,2,2,0,5,5,8],
  #[30,1,1,0,1,0,5,5,8],
  #[17,0,0,1,4,0,5,5,8],
  #[24,0,0,3,1,0,5,5,8],
  #[35,0,0,0,1,0,5,5,8],
  #[18,0,0,2,3,0,5,5,8],
  #[26,1,1,0,2,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[19,0,0,3,2,0,5,5,8],
  #[31,0,0,0,2,0,5,2,2],
  #[36,2,0,0,0,0,2,5,8],
  #[21,1,1,0,3,0,5,5,8],
  #[32,0,0,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 28 51 := by
  apply bounded_of_rows 14 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w52 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,4,6],
  #[34,0,1,1,0,0,4,5,8],
  #[20,0,1,1,3,0,5,4,6],
  #[29,0,0,3,0,0,4,5,8],
  #[15,0,0,3,3,0,5,5,8],
  #[26,1,0,1,2,0,5,4,6],
  #[37,0,0,1,0,0,4,5,8],
  #[23,0,0,1,3,0,5,4,6],
  #[30,0,1,2,0,0,4,5,8],
  #[16,0,1,2,3,0,5,5,8],
  #[27,1,1,0,2,0,5,3,4],
  #[38,0,1,0,0,0,3,5,8],
  #[25,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 28 52 := by
  apply bounded_of_rows 14 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],
  #[26,0,1,1,2,0,5,4,6],
  #[38,0,0,1,0,0,4,5,8],
  #[22,0,1,2,2,0,5,4,6],
  #[34,0,0,2,0,0,4,5,8],
  #[21,1,0,0,4,0,5,4,6],
  #[30,0,0,3,0,0,4,5,8],
  #[17,1,0,1,4,0,5,5,8],
  #[28,1,1,0,2,0,5,2,2],
  #[40,1,0,0,0,0,2,5,8],
  #[28,0,0,0,3,0,5,4,6],
  #[36,1,0,1,0,0,4,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[35,0,1,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 28 53 := by
  apply bounded_of_rows 14 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,5,8],
  #[28,1,0,1,2,0,5,2,2],
  #[41,1,0,0,0,0,2,5,8],
  #[27,0,0,3,1,0,5,2,2],
  #[39,2,0,0,0,0,2,5,8],
  #[27,0,1,1,2,0,5,3,4],
  #[40,0,1,0,0,0,3,5,8],
  #[29,0,0,0,3,0,5,3,4],
  #[38,1,1,0,0,0,3,5,8],
  #[27,1,0,0,3,0,5,3,4],
  #[36,2,1,0,0,0,3,5,8],
  #[26,0,0,2,2,0,5,4,6],
  #[39,0,0,1,0,0,4,5,8],
  #[27,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 28 54 := by
  apply bounded_of_rows 14 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,5,8],
  #[30,0,0,1,2,0,5,5,8],
  #[17,0,0,2,4,0,5,5,8],
  #[29,1,1,0,2,0,5,5,8],
  #[20,0,0,0,5,0,5,5,8],
  #[31,0,0,2,1,0,5,5,8],
  #[18,0,0,3,3,0,5,5,8],
  #[34,0,0,0,2,0,5,5,8],
  #[21,0,0,1,4,0,5,4,6],
  #[32,0,0,3,0,0,4,5,8],
  #[20,1,1,0,4,0,5,5,8],
  #[35,0,0,1,1,0,5,5,8],
  #[22,0,0,2,3,0,5,5,8],
  #[35,1,1,0,1,0,5,1,1]]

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

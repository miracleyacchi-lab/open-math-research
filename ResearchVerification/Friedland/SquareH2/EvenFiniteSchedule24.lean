import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w24 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,4,6],
  #[7,1,1,1,0,0,4,4,6],
  #[1,2,0,3,0,0,4,4,6],
  #[10,1,0,1,0,0,4,4,6],
  #[2,2,1,2,0,0,4,3,4],
  #[11,1,1,0,0,0,3,4,6],
  #[5,2,0,2,0,0,4,2,2],
  #[14,1,0,0,0,0,2,4,6],
  #[5,2,1,1,0,0,4,4,6],
  #[2,0,1,3,0,0,4,4,6],
  #[8,2,0,1,0,0,4,4,6],
  #[6,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 24 24 := by
  apply bounded_of_rows 12 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[5,1,1,2,0,0,4,1,1],
  #[17,0,0,0,0,0,1,4,6],
  #[9,2,0,1,0,0,4,4,6],
  #[6,1,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 24 25 := by
  apply bounded_of_rows 12 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w26 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,4,6],
  #[14,0,0,1,0,0,4,4,6],
  #[10,0,0,2,0,0,4,4,6],
  #[6,0,0,3,0,0,4,4,6],
  #[3,0,0,4,0,0,4,3,4],
  #[11,2,1,0,0,0,3,4,6],
  #[7,2,1,1,0,0,4,4,6],
  #[3,2,1,2,0,0,4,4,6],
  #[0,2,1,3,0,0,4,3,4],
  #[13,1,1,0,0,0,3,4,6],
  #[9,1,1,1,0,0,4,4,6],
  #[7,1,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 24 26 := by
  apply bounded_of_rows 12 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],
  #[14,1,1,0,0,0,3,4,6],
  #[11,2,0,1,0,0,4,4,6],
  #[11,0,0,2,0,0,4,4,6],
  #[6,1,1,2,0,0,4,4,6],
  #[3,2,0,3,0,0,4,4,6],
  #[4,0,0,4,0,0,4,2,2],
  #[15,2,0,0,0,0,2,4,6],
  #[15,0,0,1,0,0,4,4,6],
  #[10,1,1,1,0,0,4,4,6],
  #[7,2,0,2,0,0,4,4,6],
  #[9,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 24 27 := by
  apply bounded_of_rows 12 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w28 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,2,2],
  #[16,2,0,0,0,0,2,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[16,0,0,1,0,0,4,4,6],
  #[12,2,0,1,0,0,4,4,6],
  #[11,1,1,1,0,0,4,4,6],
  #[12,0,0,2,0,0,4,4,6],
  #[8,2,0,2,0,0,4,4,6],
  #[7,1,1,2,0,0,4,4,6],
  #[8,0,0,3,0,0,4,4,6],
  #[4,2,0,3,0,0,4,4,6],
  #[5,1,1,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 24 28 := by
  apply bounded_of_rows 12 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 24 29 := by
  apply bounded_of_rows 12 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],
  #[3,0,1,4,0,0,4,4,6],
  #[4,1,0,4,0,0,4,4,6],
  #[3,2,1,3,0,0,4,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[8,1,0,3,0,0,4,4,6],
  #[7,2,1,2,0,0,4,4,6],
  #[11,0,1,2,0,0,4,4,6],
  #[12,1,0,2,0,0,4,4,6],
  #[11,2,1,1,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[17,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 24 30 := by
  apply bounded_of_rows 12 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],
  #[3,2,0,4,0,0,4,4,6],
  #[6,1,1,3,0,0,4,4,6],
  #[11,0,0,3,0,0,4,4,6],
  #[11,2,0,2,0,0,4,4,6],
  #[14,1,1,1,0,0,4,4,6],
  #[19,0,0,1,0,0,4,2,2],
  #[18,2,0,0,0,0,2,4,6],
  #[2,1,1,4,0,0,4,4,6],
  #[7,0,0,4,0,0,4,4,6],
  #[7,2,0,3,0,0,4,4,6],
  #[11,1,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 24 31 := by
  apply bounded_of_rows 12 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,6],
  #[6,1,0,4,0,0,4,4,6],
  #[10,1,0,3,0,0,4,4,6],
  #[14,1,0,2,0,0,4,4,6],
  #[18,1,0,1,0,0,4,2,2],
  #[21,1,0,0,0,0,2,4,6],
  #[4,2,0,4,0,0,4,4,6],
  #[8,2,0,3,0,0,4,4,6],
  #[12,2,0,2,0,0,4,4,6],
  #[16,2,0,1,0,0,4,2,2],
  #[19,2,0,0,0,0,2,4,6],
  #[6,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 24 32 := by
  apply bounded_of_rows 12 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1],
  #[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1],
  #[24,0,0,0,0,0,1,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[17,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 24 33 := by
  apply bounded_of_rows 12 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[15,2,1,1,0,0,4,1,1],
  #[25,0,0,0,0,0,1,4,6],
  #[9,1,1,3,0,0,4,4,6],
  #[16,2,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 24 34 := by
  apply bounded_of_rows 12 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],
  #[12,0,1,3,0,0,4,4,6],
  #[18,2,0,1,0,0,4,4,6],
  #[4,2,1,4,0,0,4,4,6],
  #[14,1,1,2,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[11,0,0,4,0,0,4,4,6],
  #[15,2,1,1,0,0,4,4,6],
  #[3,2,0,5,0,0,4,4,6],
  #[13,1,0,3,0,0,4,4,6],
  #[22,0,0,1,0,0,4,4,6],
  #[9,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 24 35 := by
  apply bounded_of_rows 12 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],
  #[12,2,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[10,1,0,4,0,0,4,4,6],
  #[18,1,1,1,0,0,4,4,6],
  #[8,0,0,5,0,0,4,4,6],
  #[17,0,1,2,0,0,4,1,1],
  #[27,0,0,0,0,0,1,4,6],
  #[12,2,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[10,1,0,4,0,0,4,4,6],
  #[19,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 24 36 := by
  apply bounded_of_rows 12 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[17,0,0,3,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[18,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 24 37 := by
  apply bounded_of_rows 12 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],
  #[14,2,1,2,0,0,4,4,6],
  #[5,1,1,5,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[8,1,0,5,0,0,4,4,6],
  #[18,2,1,1,0,0,4,4,6],
  #[9,1,1,4,0,0,4,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[12,1,0,4,0,0,4,3,4],
  #[22,2,1,0,0,0,3,4,6],
  #[13,1,1,3,0,0,4,2,2],
  #[26,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 24 38 := by
  apply bounded_of_rows 12 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,4,6],
  #[19,0,1,2,0,0,4,4,6],
  #[11,0,0,5,0,0,4,4,6],
  #[24,1,0,1,0,0,4,4,6],
  #[13,1,1,3,0,0,4,4,6],
  #[5,1,0,6,0,0,4,4,6],
  #[18,2,0,2,0,0,4,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[26,0,0,1,0,0,4,4,6],
  #[15,0,1,3,0,0,4,4,6],
  #[7,0,0,6,0,0,4,4,6],
  #[22,1,0,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 24 39 := by
  apply bounded_of_rows 12 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,4,6],
  #[19,2,0,2,0,0,4,4,6],
  #[11,1,1,4,0,0,4,3,4],
  #[28,0,1,0,0,0,3,4,6],
  #[16,2,1,2,0,0,4,4,6],
  #[10,1,0,5,0,0,4,4,6],
  #[27,0,0,1,0,0,4,4,6],
  #[15,2,0,3,0,0,4,4,6],
  #[7,1,1,5,0,0,4,4,6],
  #[24,0,1,1,0,0,4,4,6],
  #[12,2,1,3,0,0,4,4,6],
  #[7,1,0,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 24 40 := by
  apply bounded_of_rows 12 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],
  #[22,1,0,2,0,0,4,4,6],
  #[12,2,0,4,0,0,4,4,6],
  #[6,0,1,6,0,0,4,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[14,1,0,4,0,0,4,4,6],
  #[5,2,0,6,0,0,4,5,8],
  #[25,1,0,0,1,0,5,4,6],
  #[16,0,0,4,0,0,4,4,6],
  #[7,1,0,6,0,0,4,5,8],
  #[27,0,0,0,1,0,5,4,6],
  #[14,2,1,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 24 41 := by
  apply bounded_of_rows 12 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],
  #[26,1,0,0,1,0,5,4,6],
  #[16,1,1,3,0,0,4,4,6],
  #[11,0,1,5,0,0,4,3,4],
  #[30,0,1,0,0,0,3,4,6],
  #[21,2,0,2,0,0,4,4,6],
  #[15,1,0,4,0,0,4,4,6],
  #[10,0,0,6,0,0,4,4,6],
  #[29,0,0,1,0,0,4,4,6],
  #[18,2,1,2,0,0,4,4,6],
  #[12,1,1,4,0,0,4,4,6],
  #[8,0,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 24 42 := by
  apply bounded_of_rows 12 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],
  #[29,0,0,0,1,0,5,4,6],
  #[18,2,0,3,0,0,4,4,6],
  #[14,0,0,5,0,0,4,4,6],
  #[6,1,1,6,0,0,4,4,6],
  #[26,2,0,1,0,0,4,4,6],
  #[22,0,0,3,0,0,4,4,6],
  #[13,1,1,4,0,0,4,4,6],
  #[7,2,0,6,0,0,4,4,6],
  #[30,0,0,1,0,0,4,5,8],
  #[25,0,0,1,1,0,5,4,6],
  #[15,2,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 24 43 := by
  apply bounded_of_rows 12 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,6],
  #[27,2,0,1,0,0,4,5,8],
  #[26,0,0,1,1,0,5,4,6],
  #[19,0,0,4,0,0,4,4,6],
  #[11,2,0,5,0,0,4,4,6],
  #[7,1,1,6,0,0,4,3,4],
  #[28,2,1,0,0,0,3,5,8],
  #[27,0,1,0,1,0,5,5,8],
  #[23,1,0,0,2,0,5,4,6],
  #[12,2,1,4,0,0,4,4,6],
  #[10,1,0,6,0,0,4,2,2],
  #[32,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 24 44 := by
  apply bounded_of_rows 12 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,4,6],
  #[30,1,0,1,0,0,4,5,8],
  #[26,1,1,0,1,0,5,5,8],
  #[24,1,0,0,2,0,5,4,6],
  #[15,1,1,4,0,0,4,4,6],
  #[9,2,1,5,0,0,4,4,6],
  #[9,0,0,7,0,0,4,3,4],
  #[29,2,1,0,0,0,3,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[24,0,1,1,1,0,5,5,8],
  #[22,0,0,1,2,0,5,4,6],
  #[14,0,1,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 24 45 := by
  apply bounded_of_rows 12 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,3,4],
  #[30,2,1,0,0,0,3,5,8],
  #[32,0,0,0,1,0,5,4,6],
  #[26,0,1,2,0,0,4,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[21,0,1,2,1,0,5,5,8],
  #[22,0,0,0,3,0,5,4,6],
  #[10,2,1,5,0,0,4,4,6],
  #[9,1,1,6,0,0,4,1,1],
  #[37,0,0,0,0,0,1,3,4],
  #[30,2,1,0,0,0,3,5,8],
  #[33,0,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 24 46 := by
  apply bounded_of_rows 12 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,3,4],
  #[35,0,1,0,0,0,3,4,6],
  #[34,0,0,1,0,0,4,4,6],
  #[31,0,1,1,0,0,4,4,6],
  #[30,0,0,2,0,0,4,4,6],
  #[27,0,1,2,0,0,4,4,6],
  #[26,0,0,3,0,0,4,5,8],
  #[26,1,0,0,2,0,5,5,8],
  #[23,1,1,0,2,0,5,5,8],
  #[22,1,0,1,2,0,5,5,8],
  #[23,0,0,0,3,0,5,5,8],
  #[22,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 24 47 := by
  apply bounded_of_rows 12 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_24

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24

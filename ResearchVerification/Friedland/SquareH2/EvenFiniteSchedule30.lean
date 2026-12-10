import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,5,8],\n  #[12,0,1,0,1,0,5,5,8],\n  #[7,0,0,1,2,0,5,5,8],\n  #[15,0,0,0,1,0,5,5,8],\n  #[8,0,1,0,2,0,5,4,6],\n  #[14,1,0,1,0,0,4,5,8],\n  #[11,0,0,0,2,0,5,3,4],\n  #[15,1,1,0,0,0,3,5,8],\n  #[10,1,0,1,1,0,5,2,2],\n  #[18,1,0,0,0,0,2,5,8],\n  #[10,1,1,0,1,0,5,4,6],\n  #[2,0,1,4,0,0,4,5,8],\n  #[13,1,0,0,1,0,5,5,8],\n  #[6,1,1,0,2,0,5,4,6],\n  #[13,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 30 30 := by
  apply bounded_of_rows 15 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,5,8],\n  #[16,0,0,0,1,0,5,5,8],\n  #[12,0,0,0,2,0,5,1,1],\n  #[21,0,0,0,0,0,1,5,8],\n  #[16,0,0,0,1,0,5,5,8],\n  #[12,0,0,0,2,0,5,1,1],\n  #[21,0,0,0,0,0,1,5,8],\n  #[16,0,0,0,1,0,5,5,8],\n  #[12,0,0,0,2,0,5,1,1],\n  #[21,0,0,0,0,0,1,5,8],\n  #[16,0,0,0,1,0,5,5,8],\n  #[12,0,0,0,2,0,5,1,1],\n  #[21,0,0,0,0,0,1,5,8],\n  #[16,0,0,0,1,0,5,5,8],\n  #[13,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 30 31 := by
  apply bounded_of_rows 15 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],\n  #[14,2,0,1,0,0,4,5,8],\n  #[13,0,0,1,1,0,5,5,8],\n  #[8,1,1,0,2,0,5,2,2],\n  #[20,1,0,0,0,0,2,4,6],\n  #[15,0,1,1,0,0,4,5,8],\n  #[11,1,0,1,1,0,5,5,8],\n  #[7,0,1,2,1,0,5,2,2],\n  #[18,2,0,0,0,0,2,5,8],\n  #[17,0,0,0,1,0,5,4,6],\n  #[10,0,0,3,0,0,4,5,8],\n  #[9,0,0,1,2,0,5,3,4],\n  #[19,0,1,0,0,0,3,5,8],\n  #[15,1,0,0,1,0,5,5,8],\n  #[11,0,1,1,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 30 32 := by
  apply bounded_of_rows 15 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,3,4],\n  #[16,2,1,0,0,0,3,5,8],\n  #[18,0,0,0,1,0,5,4,6],\n  #[12,0,1,2,0,0,4,5,8],\n  #[13,0,0,0,2,0,5,5,8],\n  #[7,0,1,2,1,0,5,5,8],\n  #[9,0,0,0,3,0,5,3,4],\n  #[20,0,1,0,0,0,3,4,6],\n  #[15,2,0,1,0,0,4,5,8],\n  #[15,0,1,0,1,0,5,4,6],\n  #[11,0,0,3,0,0,4,5,8],\n  #[10,0,1,0,2,0,5,5,8],\n  #[7,0,0,3,1,0,5,2,2],\n  #[21,1,0,0,0,0,2,4,6],\n  #[20,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 30 33 := by
  apply bounded_of_rows 15 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,2,2],\n  #[20,2,0,0,0,0,2,3,4],\n  #[19,1,1,0,0,0,3,4,6],\n  #[20,0,0,1,0,0,4,4,6],\n  #[16,2,0,1,0,0,4,5,8],\n  #[19,0,0,0,1,0,5,4,6],\n  #[16,0,0,2,0,0,4,5,8],\n  #[14,1,1,0,1,0,5,5,8],\n  #[15,0,0,1,1,0,5,4,6],\n  #[12,0,0,3,0,0,4,5,8],\n  #[14,0,0,0,2,0,5,5,8],\n  #[11,0,0,2,1,0,5,5,8],\n  #[9,1,1,0,2,0,5,5,8],\n  #[10,0,0,1,2,0,5,5,8],\n  #[9,0,0,3,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 30 34 := by
  apply bounded_of_rows 15 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 30 35 := by
  apply bounded_of_rows 15 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,5,8],\n  #[8,0,0,2,2,0,5,5,8],\n  #[9,0,1,1,2,0,5,5,8],\n  #[12,0,0,1,2,0,5,5,8],\n  #[13,0,1,0,2,0,5,5,8],\n  #[16,0,0,0,2,0,5,5,8],\n  #[15,1,0,1,1,0,5,5,8],\n  #[16,1,1,0,1,0,5,5,8],\n  #[19,1,0,0,1,0,5,4,6],\n  #[18,2,0,1,0,0,4,3,4],\n  #[19,2,1,0,0,0,3,2,2],\n  #[21,2,0,0,0,0,2,5,8],\n  #[6,1,1,0,3,0,5,5,8],\n  #[9,1,0,0,3,0,5,5,8],\n  #[10,0,0,3,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 30 36 := by
  apply bounded_of_rows 15 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,5,8],\n  #[12,0,0,0,3,0,5,5,8],\n  #[12,1,1,0,2,0,5,4,6],\n  #[15,0,0,3,0,0,4,4,6],\n  #[19,0,0,2,0,0,4,4,6],\n  #[23,0,0,1,0,0,4,1,1],\n  #[26,0,0,0,0,0,1,5,8],\n  #[12,0,0,0,3,0,5,5,8],\n  #[12,1,1,0,2,0,5,4,6],\n  #[15,0,0,3,0,0,4,4,6],\n  #[19,0,0,2,0,0,4,4,6],\n  #[23,0,0,1,0,0,4,1,1],\n  #[26,0,0,0,0,0,1,5,8],\n  #[12,0,0,0,3,0,5,5,8],\n  #[13,1,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 30 37 := by
  apply bounded_of_rows 15 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,5,8],\n  #[11,0,0,3,1,0,5,5,8],\n  #[16,0,1,1,1,0,5,5,8],\n  #[23,0,0,0,1,0,5,2,2],\n  #[25,1,0,0,0,0,2,5,8],\n  #[11,0,1,1,2,0,5,5,8],\n  #[18,0,0,0,2,0,5,5,8],\n  #[21,1,0,0,1,0,5,2,2],\n  #[23,2,0,0,0,0,2,5,8],\n  #[13,0,0,0,3,0,5,5,8],\n  #[16,1,0,0,2,0,5,4,6],\n  #[20,0,0,2,0,0,4,3,4],\n  #[24,0,1,0,0,0,3,5,8],\n  #[11,1,0,0,3,0,5,5,8],\n  #[16,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 30 38 := by
  apply bounded_of_rows 15 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,8],\n  #[15,0,0,1,2,0,5,5,8],\n  #[19,1,1,0,1,0,5,2,2],\n  #[24,2,0,0,0,0,2,5,8],\n  #[12,0,0,3,1,0,5,5,8],\n  #[20,0,0,1,1,0,5,3,4],\n  #[23,1,1,0,0,0,3,5,8],\n  #[14,0,0,0,3,0,5,4,6],\n  #[17,0,0,3,0,0,4,4,6],\n  #[24,0,0,1,0,0,4,5,8],\n  #[11,0,0,2,2,0,5,5,8],\n  #[19,0,0,0,2,0,5,4,6],\n  #[20,2,0,1,0,0,4,5,8],\n  #[9,1,1,0,3,0,5,5,8],\n  #[17,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 30 39 := by
  apply bounded_of_rows 15 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,5,8],\n  #[15,1,1,0,2,0,5,4,6],\n  #[22,0,1,1,0,0,4,5,8],\n  #[12,0,1,0,3,0,5,4,6],\n  #[18,0,0,3,0,0,4,3,4],\n  #[26,0,1,0,0,0,3,5,8],\n  #[14,1,0,1,2,0,5,4,6],\n  #[21,0,0,2,0,0,4,5,8],\n  #[11,0,0,1,3,0,5,5,8],\n  #[18,1,0,0,2,0,5,4,6],\n  #[25,0,0,1,0,0,4,5,8],\n  #[15,0,0,0,3,0,5,4,6],\n  #[19,0,1,2,0,0,4,1,1],\n  #[29,0,0,0,0,0,1,5,8],\n  #[16,1,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 30 40 := by
  apply bounded_of_rows 15 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,8],\n  #[18,0,0,2,1,0,5,3,4],\n  #[25,1,1,0,0,0,3,5,8],\n  #[17,0,0,1,2,0,5,4,6],\n  #[22,2,0,1,0,0,4,5,8],\n  #[16,0,0,0,3,0,5,4,6],\n  #[22,0,0,2,0,0,4,5,8],\n  #[11,1,1,0,3,0,5,5,8],\n  #[21,0,0,1,1,0,5,5,8],\n  #[9,0,0,3,2,0,5,5,8],\n  #[21,0,0,0,2,0,5,2,2],\n  #[26,2,0,0,0,0,2,5,8],\n  #[16,1,1,0,2,0,5,4,6],\n  #[26,0,0,1,0,0,4,5,8],\n  #[15,0,0,3,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 30 41 := by
  apply bounded_of_rows 15 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,8],\n  #[21,0,0,0,2,0,5,5,8],\n  #[12,0,0,0,4,0,5,5,8],\n  #[19,0,1,1,1,0,5,5,8],\n  #[10,0,1,1,3,0,5,4,6],\n  #[19,0,0,3,0,0,4,5,8],\n  #[10,0,0,3,2,0,5,5,8],\n  #[20,1,0,1,1,0,5,5,8],\n  #[11,1,0,1,3,0,5,5,8],\n  #[22,0,0,1,1,0,5,5,8],\n  #[13,0,0,1,3,0,5,4,6],\n  #[20,0,1,2,0,0,4,5,8],\n  #[11,0,1,2,2,0,5,5,8],\n  #[21,1,1,0,1,0,5,5,8],\n  #[13,1,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 30 42 := by
  apply bounded_of_rows 15 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],\n  #[20,0,0,3,0,0,4,5,8],\n  #[14,0,0,1,3,0,5,4,6],\n  #[24,0,0,2,0,0,4,5,8],\n  #[18,0,0,0,3,0,5,4,6],\n  #[28,0,0,1,0,0,4,5,8],\n  #[18,1,1,0,2,0,5,1,1],\n  #[32,0,0,0,0,0,1,4,6],\n  #[20,0,0,3,0,0,4,5,8],\n  #[14,0,0,1,3,0,5,4,6],\n  #[24,0,0,2,0,0,4,5,8],\n  #[18,0,0,0,3,0,5,4,6],\n  #[28,0,0,1,0,0,4,5,8],\n  #[18,1,1,0,2,0,5,1,1],\n  #[33,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 30 43 := by
  apply bounded_of_rows 15 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w44 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,8],\n  #[24,0,0,1,1,0,5,5,8],\n  #[16,0,0,2,2,0,5,3,4],\n  #[26,2,1,0,0,0,3,5,8],\n  #[21,1,0,0,2,0,5,5,8],\n  #[13,1,0,1,3,0,5,5,8],\n  #[28,0,0,0,1,0,5,5,8],\n  #[19,0,0,1,2,0,5,5,8],\n  #[11,0,0,2,3,0,5,4,6],\n  #[22,0,1,2,0,0,4,5,8],\n  #[17,1,0,0,3,0,5,3,4],\n  #[28,1,1,0,0,0,3,5,8],\n  #[23,0,0,0,2,0,5,5,8],\n  #[15,0,0,1,3,0,5,4,6],\n  #[27,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_44 : BoundedSquare 30 44 := by
  apply bounded_of_rows 15 44 w44
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,5,8],\n  #[24,1,1,0,1,0,5,5,8],\n  #[17,0,0,3,1,0,5,5,8],\n  #[12,0,0,2,3,0,5,4,6],\n  #[26,0,0,2,0,0,4,5,8],\n  #[20,0,0,1,2,0,5,5,8],\n  #[15,0,0,0,4,0,5,5,8],\n  #[29,0,0,0,1,0,5,5,8],\n  #[19,1,1,0,2,0,5,5,8],\n  #[13,0,0,3,2,0,5,4,6],\n  #[26,2,0,1,0,0,4,5,8],\n  #[21,0,0,2,1,0,5,5,8],\n  #[16,0,0,1,3,0,5,4,6],\n  #[30,0,0,1,0,0,4,5,8],\n  #[25,0,0,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 30 45 := by
  apply bounded_of_rows 15 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,6],\n  #[27,0,0,2,0,0,4,5,8],\n  #[20,1,1,0,2,0,5,5,8],\n  #[17,0,0,1,3,0,5,3,4],\n  #[32,0,1,0,0,0,3,4,6],\n  #[24,0,1,2,0,0,4,5,8],\n  #[19,1,0,1,2,0,5,5,8],\n  #[14,0,1,1,3,0,5,4,6],\n  #[31,0,0,1,0,0,4,4,6],\n  #[23,0,0,3,0,0,4,5,8],\n  #[20,0,0,0,3,0,5,5,8],\n  #[13,0,0,2,3,0,5,4,6],\n  #[28,0,1,1,0,0,4,5,8],\n  #[23,1,0,0,2,0,5,5,8],\n  #[18,0,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 30 46 := by
  apply bounded_of_rows 15 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w47 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,4,6],\n  #[29,0,1,1,0,0,4,4,6],\n  #[24,0,0,3,0,0,4,5,8],\n  #[20,1,0,1,2,0,5,5,8],\n  #[17,0,0,1,3,0,5,5,8],\n  #[11,0,1,2,3,0,5,4,6],\n  #[28,2,0,1,0,0,4,5,8],\n  #[25,1,0,1,1,0,5,5,8],\n  #[22,0,0,1,2,0,5,5,8],\n  #[15,0,1,2,2,0,5,5,8],\n  #[12,1,1,0,4,0,5,4,6],\n  #[30,1,0,1,0,0,4,5,8],\n  #[27,0,0,1,1,0,5,5,8],\n  #[20,0,1,2,1,0,5,5,8],\n  #[18,1,1,0,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_47 : BoundedSquare 30 47 := by
  apply bounded_of_rows 15 47 w47
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w48 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,6],\n  #[31,1,0,1,0,0,4,5,8],\n  #[27,1,1,0,1,0,5,5,8],\n  #[25,1,0,0,2,0,5,5,8],\n  #[20,0,0,3,1,0,5,5,8],\n  #[16,0,1,2,2,0,5,5,8],\n  #[15,0,0,2,3,0,5,2,2],\n  #[33,2,0,0,0,0,2,4,6],\n  #[30,0,1,1,0,0,4,5,8],\n  #[28,0,0,1,1,0,5,5,8],\n  #[24,0,1,0,2,0,5,5,8],\n  #[22,0,0,0,3,0,5,5,8],\n  #[16,1,0,1,3,0,5,5,8],\n  #[13,1,1,0,4,0,5,3,4],\n  #[33,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_48 : BoundedSquare 30 48 := by
  apply bounded_of_rows 15 48 w48
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,3,4],\n  #[31,2,1,0,0,0,3,5,8],\n  #[33,0,0,0,1,0,5,6,10],\n  #[32,0,0,0,0,1,6,5,8],\n  #[28,0,0,0,2,0,5,5,8],\n  #[22,0,1,2,1,0,5,5,8],\n  #[23,0,0,0,3,0,5,5,8],\n  #[17,0,1,2,2,0,5,5,8],\n  #[18,0,0,0,4,0,5,5,8],\n  #[13,0,1,2,3,0,5,2,2],\n  #[34,2,0,0,0,0,2,4,6],\n  #[32,1,0,1,0,0,4,4,6],\n  #[30,0,0,2,0,0,4,5,8],\n  #[27,1,0,1,1,0,5,5,8],\n  #[26,0,0,2,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 30 49 := by
  apply bounded_of_rows 15 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,3,4],\n  #[36,0,1,0,0,0,3,4,6],\n  #[35,0,0,1,0,0,4,4,6],\n  #[32,0,1,1,0,0,4,4,6],\n  #[31,0,0,2,0,0,4,6,10],\n  #[33,0,0,0,0,1,6,6,10],\n  #[30,0,1,0,0,1,6,6,10],\n  #[29,0,0,1,0,1,6,5,8],\n  #[24,1,1,0,2,0,5,5,8],\n  #[23,1,0,1,2,0,5,6,10],\n  #[27,0,0,0,0,2,6,5,8],\n  #[21,0,1,0,3,0,5,5,8],\n  #[20,0,0,1,3,0,5,5,8],\n  #[17,0,1,1,3,0,5,5,8],\n  #[17,0,0,2,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 30 50 := by
  apply bounded_of_rows 15 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w51 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[40,0,0,0,0,0,1,1,1],\n  #[41,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_51 : BoundedSquare 30 51 := by
  apply bounded_of_rows 15 51 w51
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w52 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,8],\n  #[14,0,1,1,4,0,5,5,8],\n  #[15,1,0,1,4,0,5,6,10],\n  #[23,0,0,0,0,3,6,5,8],\n  #[18,0,1,0,4,0,5,6,10],\n  #[22,1,0,0,1,2,6,6,10],\n  #[22,0,1,1,0,2,6,6,10],\n  #[23,1,0,1,0,2,6,6,10],\n  #[25,0,0,0,2,1,6,6,10],\n  #[26,0,1,0,0,2,6,6,10],\n  #[27,1,0,0,0,2,6,6,10],\n  #[25,1,1,0,1,1,6,6,10],\n  #[27,0,0,2,0,1,6,6,10],\n  #[30,0,0,0,1,1,6,5,8],\n  #[29,0,1,0,2,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_52 : BoundedSquare 30 52 := by
  apply bounded_of_rows 15 52 w52
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w53 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,5,8],\n  #[15,0,0,3,3,0,5,6,10],\n  #[20,1,1,0,1,2,6,6,10],\n  #[25,0,0,0,1,2,6,6,10],\n  #[26,0,0,1,0,2,6,6,10],\n  #[26,2,0,0,0,2,6,6,10],\n  #[28,0,1,0,1,1,6,6,10],\n  #[29,0,1,1,0,1,6,5,8],\n  #[32,0,0,0,2,0,5,6,10],\n  #[34,1,0,0,0,1,6,4,6],\n  #[34,0,0,2,0,0,4,4,6],\n  #[34,2,0,1,0,0,4,3,4],\n  #[37,1,1,0,0,0,3,1,1],\n  #[41,0,0,0,0,0,1,5,8],\n  #[16,0,0,3,3,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_53 : BoundedSquare 30 53 := by
  apply bounded_of_rows 15 53 w53
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w54 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,8],\n  #[19,0,0,1,4,0,5,6,10],\n  #[24,0,1,1,0,2,6,6,10],\n  #[27,2,0,0,0,2,6,6,10],\n  #[32,0,0,0,1,1,6,6,10],\n  #[34,0,1,0,0,1,6,5,8],\n  #[36,1,0,0,1,0,5,3,4],\n  #[37,1,1,0,0,0,3,5,8],\n  #[18,0,0,0,5,0,5,6,10],\n  #[23,0,1,0,1,2,6,6,10],\n  #[27,0,0,1,0,2,6,6,10],\n  #[27,1,1,0,1,1,6,6,10],\n  #[31,1,0,1,0,1,6,6,10],\n  #[37,0,0,0,0,1,6,4,6],\n  #[36,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_54 : BoundedSquare 30 54 := by
  apply bounded_of_rows 15 54 w54
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w55 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,10],\n  #[26,0,0,0,0,3,6,6,10],\n  #[28,0,0,1,0,2,6,6,10],\n  #[30,0,0,2,0,1,6,6,10],\n  #[35,0,1,0,0,1,6,4,6],\n  #[37,0,1,1,0,0,4,1,1],\n  #[43,0,0,0,0,0,1,6,10],\n  #[26,0,0,0,0,3,6,6,10],\n  #[28,0,0,1,0,2,6,6,10],\n  #[30,0,0,2,0,1,6,6,10],\n  #[35,0,1,0,0,1,6,4,6],\n  #[37,0,1,1,0,0,4,1,1],\n  #[43,0,0,0,0,0,1,6,10],\n  #[26,0,0,0,0,3,6,6,10],\n  #[29,0,0,1,0,2,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_55 : BoundedSquare 30 55 := by
  apply bounded_of_rows 15 55 w55
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w56 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,10],\n  #[23,1,1,0,1,2,6,6,10],\n  #[30,0,1,0,0,2,6,6,10],\n  #[33,1,0,1,0,1,6,5,8],\n  #[38,1,0,0,1,0,5,1,1],\n  #[44,0,0,0,0,0,1,6,10],\n  #[23,1,1,0,1,2,6,6,10],\n  #[30,0,1,0,0,2,6,6,10],\n  #[33,1,0,1,0,1,6,5,8],\n  #[38,1,0,0,1,0,5,1,1],\n  #[44,0,0,0,0,0,1,6,10],\n  #[23,1,1,0,1,2,6,6,10],\n  #[30,0,1,0,0,2,6,6,10],\n  #[33,1,0,1,0,1,6,5,8],\n  #[38,1,0,0,1,0,5,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_56 : BoundedSquare 30 56 := by
  apply bounded_of_rows 15 56 w56
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,10],\n  #[26,0,0,2,0,2,6,6,10],\n  #[32,0,1,0,1,1,6,5,8],\n  #[36,1,1,0,1,0,5,1,1],\n  #[45,0,0,0,0,0,1,6,10],\n  #[26,0,0,2,0,2,6,6,10],\n  #[32,0,1,0,1,1,6,5,8],\n  #[36,1,1,0,1,0,5,1,1],\n  #[45,0,0,0,0,0,1,6,10],\n  #[26,0,0,2,0,2,6,6,10],\n  #[32,0,1,0,1,1,6,5,8],\n  #[36,1,1,0,1,0,5,1,1],\n  #[45,0,0,0,0,0,1,6,10],\n  #[26,0,0,2,0,2,6,6,10],\n  #[33,0,1,0,1,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 30 57 := by
  apply bounded_of_rows 15 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w58 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,10],\n  #[28,1,0,0,1,2,6,6,10],\n  #[36,0,0,0,1,1,6,4,6],\n  #[39,0,1,1,0,0,4,6,10],\n  #[25,0,0,0,2,2,6,6,10],\n  #[30,1,1,0,0,2,6,6,10],\n  #[38,0,1,0,0,1,6,2,2],\n  #[42,2,0,0,0,0,2,6,10],\n  #[27,0,1,0,1,2,6,6,10],\n  #[33,0,0,2,0,1,6,5,8],\n  #[39,1,0,0,1,0,5,6,10],\n  #[23,1,0,1,0,3,6,6,10],\n  #[31,0,0,1,0,2,6,5,8],\n  #[37,0,0,0,2,0,5,3,4],\n  #[42,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 30 58 := by
  apply bounded_of_rows 15 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w59 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,6,10],\n  #[29,0,1,1,0,2,6,5,8],\n  #[38,0,0,0,2,0,5,2,2],\n  #[45,1,0,0,0,0,2,6,10],\n  #[31,0,0,0,1,2,6,6,10],\n  #[38,0,0,1,0,1,6,2,2],\n  #[43,2,0,0,0,0,2,6,10],\n  #[29,1,0,0,1,2,6,6,10],\n  #[36,1,0,1,0,1,6,3,4],\n  #[44,0,1,0,0,0,3,6,10],\n  #[28,0,0,2,0,2,6,5,8],\n  #[35,0,1,0,2,0,5,3,4],\n  #[42,1,1,0,0,0,3,6,10],\n  #[28,0,1,0,1,2,6,6,10],\n  #[36,0,1,1,0,1,6,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_59 : BoundedSquare 30 59 := by
  apply bounded_of_rows 15 59 w59
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_30

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30

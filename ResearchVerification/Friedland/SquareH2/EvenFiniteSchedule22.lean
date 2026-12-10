import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w22 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,2,2],\n  #[11,2,0,0,0,0,2,2,2],\n  #[7,4,0,0,0,0,2,2,2],\n  #[3,6,0,0,0,0,2,2,2],\n  #[0,8,0,0,0,0,2,1,1],\n  #[15,0,0,0,0,0,1,2,2],\n  #[11,2,0,0,0,0,2,2,2],\n  #[7,4,0,0,0,0,2,2,2],\n  #[3,6,0,0,0,0,2,3,4],\n  #[5,2,2,0,0,0,3,3,4],\n  #[5,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 22 22 := by
  apply bounded_of_rows 11 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w23 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[16,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 22 23 := by
  apply bounded_of_rows 11 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1],\n  #[17,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 22 24 := by
  apply bounded_of_rows 11 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,4],\n  #[2,0,6,0,0,0,3,2,2],\n  #[0,10,0,0,0,0,2,2,2],\n  #[15,2,0,0,0,0,2,4,6],\n  #[5,0,1,3,0,0,4,3,4],\n  #[6,1,4,0,0,0,3,2,2],\n  #[10,5,0,0,0,0,2,1,1],\n  #[19,0,0,0,0,0,1,3,4],\n  #[2,0,6,0,0,0,3,2,2],\n  #[0,10,0,0,0,0,2,2,2],\n  #[16,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 22 27 := by
  apply bounded_of_rows 11 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w28 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,4,6],\n  #[6,2,1,2,0,0,4,4,6],\n  #[14,1,0,1,0,0,4,4,6],\n  #[5,0,0,4,0,0,4,4,6],\n  #[9,2,0,2,0,0,4,3,4],\n  #[15,1,1,0,0,0,3,4,6],\n  #[6,0,1,3,0,0,4,4,6],\n  #[10,2,1,1,0,0,4,2,2],\n  #[18,1,0,0,0,0,2,4,6],\n  #[9,0,0,3,0,0,4,4,6],\n  #[13,2,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 22 28 := by
  apply bounded_of_rows 11 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,6],\n  #[11,0,1,2,0,0,4,2,2],\n  #[17,2,0,0,0,0,2,4,6],\n  #[7,2,1,2,0,0,4,3,4],\n  #[16,1,1,0,0,0,3,4,6],\n  #[8,1,0,3,0,0,4,4,6],\n  #[17,0,0,1,0,0,4,4,6],\n  #[7,0,1,3,0,0,4,4,6],\n  #[13,2,0,1,0,0,4,4,6],\n  #[3,2,1,3,0,0,4,4,6],\n  #[14,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 22 29 := by
  apply bounded_of_rows 11 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,4,6],\n  #[10,2,0,2,0,0,4,4,6],\n  #[2,1,1,4,0,0,4,4,6],\n  #[12,1,0,2,0,0,4,4,6],\n  #[4,0,1,4,0,0,4,4,6],\n  #[14,0,0,2,0,0,4,4,6],\n  #[3,2,0,4,0,0,4,4,6],\n  #[11,2,1,1,0,0,4,4,6],\n  #[5,1,0,4,0,0,4,4,6],\n  #[13,1,1,1,0,0,4,4,6],\n  #[8,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 22 30 := by
  apply bounded_of_rows 11 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,6],\n  #[13,1,0,2,0,0,4,4,6],\n  #[4,2,0,4,0,0,4,4,6],\n  #[16,0,1,1,0,0,4,4,6],\n  #[7,1,1,3,0,0,4,3,4],\n  #[16,2,1,0,0,0,3,4,6],\n  #[12,0,0,3,0,0,4,2,2],\n  #[21,1,0,0,0,0,2,4,6],\n  #[11,2,0,2,0,0,4,4,6],\n  #[5,0,1,4,0,0,4,4,6],\n  #[15,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 22 31 := by
  apply bounded_of_rows 11 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,4,6],\n  #[13,2,1,1,0,0,4,4,6],\n  #[8,1,1,3,0,0,4,2,2],\n  #[20,2,0,0,0,0,2,4,6],\n  #[14,1,0,2,0,0,4,4,6],\n  #[9,0,0,4,0,0,4,3,4],\n  #[19,1,1,0,0,0,3,4,6],\n  #[13,0,1,2,0,0,4,4,6],\n  #[5,2,0,4,0,0,4,4,6],\n  #[20,0,0,1,0,0,4,4,6],\n  #[11,2,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 22 32 := by
  apply bounded_of_rows 11 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,4,6],\n  #[16,1,1,1,0,0,4,4,6],\n  #[9,2,0,3,0,0,4,4,6],\n  #[6,0,0,5,0,0,4,4,6],\n  #[17,2,0,1,0,0,4,4,6],\n  #[13,0,0,3,0,0,4,4,6],\n  #[5,1,1,4,0,0,4,4,6],\n  #[21,0,0,1,0,0,4,4,6],\n  #[12,1,1,2,0,0,4,4,6],\n  #[6,2,0,4,0,0,4,3,4],\n  #[21,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 22 33 := by
  apply bounded_of_rows 11 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w34 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,4,6],\n  #[19,0,1,1,0,0,4,4,6],\n  #[14,0,0,3,0,0,4,4,6],\n  #[8,0,1,4,0,0,4,3,4],\n  #[23,0,1,0,0,0,3,4,6],\n  #[18,0,0,2,0,0,4,4,6],\n  #[11,0,1,3,0,0,4,4,6],\n  #[7,0,0,5,0,0,4,4,6],\n  #[22,0,0,1,0,0,4,4,6],\n  #[15,0,1,2,0,0,4,4,6],\n  #[11,0,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_34 : BoundedSquare 22 34 := by
  apply bounded_of_rows 11 34 w34
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,6],\n  #[21,1,0,1,0,0,4,4,6],\n  #[15,2,0,2,0,0,4,4,6],\n  #[12,0,1,3,0,0,4,4,6],\n  #[7,1,1,4,0,0,4,2,2],\n  #[25,1,0,0,0,0,2,4,6],\n  #[19,2,0,1,0,0,4,4,6],\n  #[16,0,1,2,0,0,4,4,6],\n  #[10,1,1,3,0,0,4,4,6],\n  #[5,2,1,4,0,0,4,2,2],\n  #[24,2,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 22 35 := by
  apply bounded_of_rows 11 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],\n  #[24,0,0,1,0,0,4,4,6],\n  #[20,0,0,2,0,0,4,4,6],\n  #[16,0,0,3,0,0,4,4,6],\n  #[12,0,0,4,0,0,4,4,6],\n  #[9,0,0,5,0,0,4,2,2],\n  #[26,1,0,0,0,0,2,4,6],\n  #[22,1,0,1,0,0,4,4,6],\n  #[18,1,0,2,0,0,4,4,6],\n  #[14,1,0,3,0,0,4,4,6],\n  #[11,1,0,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 22 36 := by
  apply bounded_of_rows 11 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,4],\n  #[24,1,1,0,0,0,3,4,6],\n  #[21,2,0,1,0,0,4,4,6],\n  #[21,0,0,2,0,0,4,4,6],\n  #[16,1,1,2,0,0,4,4,6],\n  #[13,2,0,3,0,0,4,4,6],\n  #[13,0,0,4,0,0,4,4,6],\n  #[8,1,1,4,0,0,4,4,6],\n  #[6,2,0,5,0,0,4,1,1],\n  #[29,0,0,0,0,0,1,3,4],\n  #[25,1,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 22 37 := by
  apply bounded_of_rows 11 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w38 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,4],\n  #[27,0,1,0,0,0,3,4,6],\n  #[26,0,0,1,0,0,4,4,6],\n  #[23,0,1,1,0,0,4,4,6],\n  #[22,0,0,2,0,0,4,4,6],\n  #[19,0,1,2,0,0,4,4,6],\n  #[18,0,0,3,0,0,4,4,6],\n  #[15,0,1,3,0,0,4,4,6],\n  #[14,0,0,4,0,0,4,4,6],\n  #[11,0,1,4,0,0,4,4,6],\n  #[11,0,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_38 : BoundedSquare 22 38 := by
  apply bounded_of_rows 11 38 w38
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,2],\n  #[29,1,0,0,0,0,2,2,2],\n  #[27,2,0,0,0,0,2,3,4],\n  #[28,0,1,0,0,0,3,3,4],\n  #[26,1,1,0,0,0,3,3,4],\n  #[24,2,1,0,0,0,3,4,6],\n  #[27,0,0,1,0,0,4,4,6],\n  #[25,1,0,1,0,0,4,4,6],\n  #[23,2,0,1,0,0,4,4,6],\n  #[24,0,1,1,0,0,4,4,6],\n  #[23,1,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 22 39 := by
  apply bounded_of_rows 11 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1],\n  #[32,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 22 40 := by
  apply bounded_of_rows 11 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w41 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],\n  #[5,2,0,6,0,0,4,4,6],\n  #[9,0,0,6,0,0,4,4,6],\n  #[8,1,1,5,0,0,4,4,6],\n  #[9,2,0,5,0,0,4,4,6],\n  #[13,0,0,5,0,0,4,4,6],\n  #[12,1,1,4,0,0,4,4,6],\n  #[13,2,0,4,0,0,4,4,6],\n  #[17,0,0,4,0,0,4,4,6],\n  #[16,1,1,3,0,0,4,4,6],\n  #[18,2,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_41 : BoundedSquare 22 41 := by
  apply bounded_of_rows 11 41 w41
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,6],\n  #[8,1,0,6,0,0,4,4,6],\n  #[11,0,1,5,0,0,4,4,6],\n  #[11,2,1,4,0,0,4,4,6],\n  #[16,1,0,4,0,0,4,4,6],\n  #[19,0,1,3,0,0,4,4,6],\n  #[19,2,1,2,0,0,4,4,6],\n  #[24,1,0,2,0,0,4,4,6],\n  #[27,0,1,1,0,0,4,3,4],\n  #[27,2,1,0,0,0,3,2,2],\n  #[33,1,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 22 42 := by
  apply bounded_of_rows 11 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,6],\n  #[9,1,0,6,0,0,4,4,6],\n  #[11,2,0,5,0,0,4,4,6],\n  #[16,0,1,4,0,0,4,4,6],\n  #[18,1,1,3,0,0,4,4,6],\n  #[20,2,1,2,0,0,4,4,6],\n  #[27,0,0,2,0,0,4,4,6],\n  #[29,1,0,1,0,0,4,2,2],\n  #[30,2,0,0,0,0,2,4,6],\n  #[8,0,1,6,0,0,4,4,6],\n  #[11,1,1,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 22 43 := by
  apply bounded_of_rows 11 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_22

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22

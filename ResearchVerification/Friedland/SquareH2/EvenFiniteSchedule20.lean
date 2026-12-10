import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w22 : Array (Array ℕ) := #[#[15,0,0,0,0,0,1,3,4],\n  #[4,0,4,0,0,0,3,2,2],\n  #[9,3,0,0,0,0,2,3,4],\n  #[1,0,5,0,0,0,3,2,2],\n  #[4,6,0,0,0,0,2,1,1],\n  #[15,0,0,0,0,0,1,3,4],\n  #[4,0,4,0,0,0,3,2,2],\n  #[9,3,0,0,0,0,2,3,4],\n  #[1,0,5,0,0,0,3,2,2],\n  #[5,6,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_22 : BoundedSquare 20 22 := by
  apply bounded_of_rows 10 22 w22
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w23 : Array (Array ℕ) := #[#[16,0,0,0,0,0,1,3,4],\n  #[4,2,3,0,0,0,3,1,1],\n  #[16,0,0,0,0,0,1,3,4],\n  #[4,2,3,0,0,0,3,1,1],\n  #[16,0,0,0,0,0,1,3,4],\n  #[4,2,3,0,0,0,3,1,1],\n  #[16,0,0,0,0,0,1,3,4],\n  #[4,2,3,0,0,0,3,1,1],\n  #[16,0,0,0,0,0,1,3,4],\n  #[5,2,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_23 : BoundedSquare 20 23 := by
  apply bounded_of_rows 10 23 w23
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w24 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,3,4],\n  #[7,1,3,0,0,0,3,1,1],\n  #[17,0,0,0,0,0,1,3,4],\n  #[7,1,3,0,0,0,3,1,1],\n  #[17,0,0,0,0,0,1,3,4],\n  #[7,1,3,0,0,0,3,1,1],\n  #[17,0,0,0,0,0,1,3,4],\n  #[7,1,3,0,0,0,3,1,1],\n  #[17,0,0,0,0,0,1,3,4],\n  #[7,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_24 : BoundedSquare 20 24 := by
  apply bounded_of_rows 10 24 w24
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w25 : Array (Array ℕ) := #[#[18,0,0,0,0,0,1,2,2],\n  #[0,9,0,0,0,0,2,3,4],\n  #[1,0,6,0,0,0,3,2,2],\n  #[12,3,0,0,0,0,2,3,4],\n  #[7,0,4,0,0,0,3,1,1],\n  #[18,0,0,0,0,0,1,2,2],\n  #[0,9,0,0,0,0,2,3,4],\n  #[1,0,6,0,0,0,3,2,2],\n  #[12,3,0,0,0,0,2,3,4],\n  #[7,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_25 : BoundedSquare 20 25 := by
  apply bounded_of_rows 10 25 w25
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w26 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,2,2],\n  #[5,7,0,0,0,0,2,3,4],\n  #[3,2,4,0,0,0,3,3,4],\n  #[0,0,7,0,0,0,3,1,1],\n  #[19,0,0,0,0,0,1,2,2],\n  #[5,7,0,0,0,0,2,3,4],\n  #[4,2,4,0,0,0,3,1,1],\n  #[19,0,0,0,0,0,1,2,2],\n  #[5,7,0,0,0,0,2,3,4],\n  #[4,2,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_26 : BoundedSquare 20 26 := by
  apply bounded_of_rows 10 26 w26
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w27 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,2,2],\n  #[8,6,0,0,0,0,2,3,4],\n  #[8,0,4,0,0,0,3,3,4],\n  #[3,0,6,0,0,0,3,1,1],\n  #[20,0,0,0,0,0,1,2,2],\n  #[8,6,0,0,0,0,2,3,4],\n  #[8,0,4,0,0,0,3,3,4],\n  #[3,0,6,0,0,0,3,1,1],\n  #[20,0,0,0,0,0,1,2,2],\n  #[9,6,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 20 27 := by
  apply bounded_of_rows 10 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w28 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,2],\n  #[11,5,0,0,0,0,2,2,2],\n  #[1,10,0,0,0,0,2,3,4],\n  #[6,0,5,0,0,0,3,3,4],\n  #[0,2,6,0,0,0,3,1,1],\n  #[21,0,0,0,0,0,1,2,2],\n  #[11,5,0,0,0,0,2,2,2],\n  #[1,10,0,0,0,0,2,3,4],\n  #[6,0,5,0,0,0,3,3,4],\n  #[0,2,6,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_28 : BoundedSquare 20 28 := by
  apply bounded_of_rows 10 28 w28
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w29 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,2],\n  #[16,3,0,0,0,0,2,2,2],\n  #[10,6,0,0,0,0,2,2,2],\n  #[4,9,0,0,0,0,2,3,4],\n  #[10,0,4,0,0,0,3,3,4],\n  #[7,0,5,0,0,0,3,3,4],\n  #[4,0,6,0,0,0,3,3,4],\n  #[2,0,7,0,0,0,3,1,1],\n  #[22,0,0,0,0,0,1,2,2],\n  #[17,3,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_29 : BoundedSquare 20 29 := by
  apply bounded_of_rows 10 29 w29
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,2,2],\n  #[19,2,0,0,0,0,2,3,4],\n  #[18,1,1,0,0,0,3,4,6],\n  #[19,0,0,1,0,0,4,4,6],\n  #[15,2,0,1,0,0,4,4,6],\n  #[14,1,1,1,0,0,4,4,6],\n  #[15,0,0,2,0,0,4,4,6],\n  #[11,2,0,2,0,0,4,4,6],\n  #[10,1,1,2,0,0,4,4,6],\n  #[12,0,0,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 20 30 := by
  apply bounded_of_rows 10 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[24,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 20 31 := by
  apply bounded_of_rows 10 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w32 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_32 : BoundedSquare 20 32 := by
  apply bounded_of_rows 10 32 w32
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w33 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_33 : BoundedSquare 20 33 := by
  apply bounded_of_rows 10 33 w33
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w35 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,3,4],\n  #[0,1,9,0,0,0,3,1,1],\n  #[27,0,0,0,0,0,1,3,4],\n  #[0,1,9,0,0,0,3,1,1],\n  #[27,0,0,0,0,0,1,4,6],\n  #[7,1,1,4,0,0,4,3,4],\n  #[5,1,7,0,0,0,3,3,4],\n  #[11,1,5,0,0,0,3,2,2],\n  #[8,10,0,0,0,0,2,2,2],\n  #[20,4,0,0,0,0,2,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_35 : BoundedSquare 20 35 := by
  apply bounded_of_rows 10 35 w35
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,6],\n  #[8,1,1,4,0,0,4,4,6],\n  #[14,0,1,3,0,0,4,4,6],\n  #[17,2,0,2,0,0,4,4,6],\n  #[23,1,0,1,0,0,4,1,1],\n  #[28,0,0,0,0,0,1,4,6],\n  #[8,1,1,4,0,0,4,4,6],\n  #[14,0,1,3,0,0,4,4,6],\n  #[17,2,0,2,0,0,4,4,6],\n  #[23,1,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 20 36 := by
  apply bounded_of_rows 10 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,6],\n  #[11,0,1,4,0,0,4,4,6],\n  #[18,0,0,3,0,0,4,4,6],\n  #[23,0,1,1,0,0,4,1,1],\n  #[29,0,0,0,0,0,1,4,6],\n  #[11,0,1,4,0,0,4,4,6],\n  #[18,0,0,3,0,0,4,4,6],\n  #[23,0,1,1,0,0,4,1,1],\n  #[29,0,0,0,0,0,1,4,6],\n  #[12,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 20 37 := by
  apply bounded_of_rows 10 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w39 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,4,6],\n  #[12,2,0,4,0,0,4,4,6],\n  #[20,2,0,2,0,0,4,2,2],\n  #[27,2,0,0,0,0,2,4,6],\n  #[11,1,1,4,0,0,4,4,6],\n  #[19,1,1,2,0,0,4,3,4],\n  #[26,1,1,0,0,0,3,4,6],\n  #[12,0,0,5,0,0,4,4,6],\n  #[20,0,0,3,0,0,4,4,6],\n  #[28,0,0,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_39 : BoundedSquare 20 39 := by
  apply bounded_of_rows 10 39 w39
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w40 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,4,6],\n  #[15,1,0,4,0,0,4,4,6],\n  #[21,2,1,1,0,0,4,4,6],\n  #[9,0,0,6,0,0,4,4,6],\n  #[16,1,1,3,0,0,4,4,6],\n  #[24,2,0,1,0,0,4,4,6],\n  #[10,0,1,5,0,0,4,4,6],\n  #[19,1,0,3,0,0,4,3,4],\n  #[25,2,1,0,0,0,3,4,6],\n  #[14,0,0,5,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_40 : BoundedSquare 20 40 := by
  apply bounded_of_rows 10 40 w40
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w42 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,6],\n  #[19,0,0,4,0,0,4,4,6],\n  #[28,1,0,1,0,0,4,4,6],\n  #[13,1,0,5,0,0,4,4,6],\n  #[22,2,0,2,0,0,4,4,6],\n  #[7,2,0,6,0,0,4,4,6],\n  #[20,0,1,3,0,0,4,3,4],\n  #[29,1,1,0,0,0,3,4,6],\n  #[14,1,1,4,0,0,4,4,6],\n  #[24,2,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_42 : BoundedSquare 20 42 := by
  apply bounded_of_rows 10 42 w42
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w43 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,6],\n  #[17,2,1,3,0,0,4,3,4],\n  #[30,1,1,0,0,0,3,4,6],\n  #[17,0,1,4,0,0,4,4,6],\n  #[27,2,0,1,0,0,4,4,6],\n  #[14,1,0,5,0,0,4,4,6],\n  #[27,0,0,2,0,0,4,4,6],\n  #[9,2,1,5,0,0,4,4,6],\n  #[22,1,1,2,0,0,4,4,6],\n  #[10,0,1,6,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_43 : BoundedSquare 20 43 := by
  apply bounded_of_rows 10 43 w43
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,6],\n  #[21,1,1,3,0,0,4,1,1],\n  #[37,0,0,0,0,0,1,4,6],\n  #[21,1,1,3,0,0,4,1,1],\n  #[37,0,0,0,0,0,1,4,6],\n  #[21,1,1,3,0,0,4,1,1],\n  #[37,0,0,0,0,0,1,4,6],\n  #[21,1,1,3,0,0,4,1,1],\n  #[37,0,0,0,0,0,1,4,6],\n  #[21,1,1,3,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 20 45 := by
  apply bounded_of_rows 10 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,4,6],\n  #[23,0,1,3,0,0,4,4,6],\n  #[11,0,0,7,0,0,4,4,6],\n  #[26,0,0,3,0,0,4,4,6],\n  #[12,0,1,6,0,0,4,4,6],\n  #[27,0,1,2,0,0,4,4,6],\n  #[15,0,0,6,0,0,4,4,6],\n  #[30,0,0,2,0,0,4,4,6],\n  #[16,0,1,5,0,0,4,4,6],\n  #[32,0,1,1,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 20 46 := by
  apply bounded_of_rows 10 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w49 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,6],\n  #[27,1,0,3,0,0,4,4,6],\n  #[14,2,0,6,0,0,4,4,6],\n  #[34,0,1,1,0,0,4,4,6],\n  #[20,1,1,4,0,0,4,4,6],\n  #[7,2,1,7,0,0,4,4,6],\n  #[29,0,0,3,0,0,4,4,6],\n  #[16,1,0,6,0,0,4,4,6],\n  #[33,2,0,1,0,0,4,4,6],\n  #[23,0,1,4,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_49 : BoundedSquare 20 49 := by
  apply bounded_of_rows 10 49 w49
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w50 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,4,6],\n  #[30,0,0,3,0,0,4,4,6],\n  #[19,0,0,6,0,0,4,3,4],\n  #[35,2,1,0,0,0,3,4,6],\n  #[23,2,1,3,0,0,4,4,6],\n  #[12,2,1,6,0,0,4,4,6],\n  #[33,1,1,1,0,0,4,4,6],\n  #[21,1,1,4,0,0,4,4,6],\n  #[10,1,1,7,0,0,4,4,6],\n  #[32,0,1,2,0,0,4,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_50 : BoundedSquare 20 50 := by
  apply bounded_of_rows 10 50 w50
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_22

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20

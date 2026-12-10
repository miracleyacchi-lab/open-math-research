import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Exact arithmetic schedules from the existing finite-region audit.
No proof of the omitted literal exceptions is claimed. -/
namespace ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

open EvenCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w27 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,2],\n  #[18,2,0,0,0,0,2,3,4],\n  #[17,1,1,0,0,0,3,3,4],\n  #[16,0,2,0,0,0,3,3,4],\n  #[12,2,2,0,0,0,3,3,4],\n  #[11,1,3,0,0,0,3,3,4],\n  #[11,0,4,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_27 : BoundedSquare 14 27 := by
  apply bounded_of_rows 7 27 w27
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w30 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1],\n  #[25,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_30 : BoundedSquare 14 30 := by
  apply bounded_of_rows 7 30 w30
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w31 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1],\n  #[26,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_31 : BoundedSquare 14 31 := by
  apply bounded_of_rows 7 31 w31
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w36 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,4],\n  #[1,0,10,0,0,0,3,3,4],\n  #[5,1,8,0,0,0,3,3,4],\n  #[9,2,6,0,0,0,3,3,4],\n  #[16,0,5,0,0,0,3,3,4],\n  #[20,1,3,0,0,0,3,3,4],\n  #[24,2,1,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_36 : BoundedSquare 14 36 := by
  apply bounded_of_rows 7 36 w36
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w37 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,4],\n  #[2,0,10,0,0,0,3,3,4],\n  #[8,0,8,0,0,0,3,3,4],\n  #[14,0,6,0,0,0,3,3,4],\n  #[20,0,4,0,0,0,3,3,4],\n  #[26,0,2,0,0,0,3,1,1],\n  #[32,0,0,0,0,0,1,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_37 : BoundedSquare 14 37 := by
  apply bounded_of_rows 7 37 w37
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w45 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,3,4],\n  #[8,1,10,0,0,0,3,3,4],\n  #[22,0,6,0,0,0,3,3,4],\n  #[32,2,1,0,0,0,3,3,4],\n  #[4,0,12,0,0,0,3,3,4],\n  #[15,2,7,0,0,0,3,3,4],\n  #[29,1,3,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_45 : BoundedSquare 14 45 := by
  apply bounded_of_rows 7 45 w45
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w46 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,3,4],\n  #[9,1,10,0,0,0,3,3,4],\n  #[22,2,5,0,0,0,3,3,4],\n  #[37,0,1,0,0,0,3,3,4],\n  #[6,1,11,0,0,0,3,3,4],\n  #[19,2,6,0,0,0,3,3,4],\n  #[35,0,2,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_46 : BoundedSquare 14 46 := by
  apply bounded_of_rows 7 46 w46
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w57 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,3,4],\n  #[18,2,10,0,0,0,3,3,4],\n  #[41,2,2,0,0,0,3,3,4],\n  #[11,1,13,0,0,0,3,3,4],\n  #[34,1,5,0,0,0,3,3,4],\n  #[4,0,16,0,0,0,3,3,4],\n  #[28,0,8,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_57 : BoundedSquare 14 57 := by
  apply bounded_of_rows 7 57 w57
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w58 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,3,4],\n  #[19,2,10,0,0,0,3,3,4],\n  #[44,1,2,0,0,0,3,3,4],\n  #[14,0,13,0,0,0,3,3,4],\n  #[36,2,4,0,0,0,3,3,4],\n  #[6,1,15,0,0,0,3,3,4],\n  #[32,0,7,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_58 : BoundedSquare 14 58 := by
  apply bounded_of_rows 7 58 w58
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w78 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,3,4],\n  #[39,0,11,0,0,0,3,3,4],\n  #[7,0,22,0,0,0,3,3,4],\n  #[49,1,7,0,0,0,3,3,4],\n  #[17,1,18,0,0,0,3,3,4],\n  #[59,2,3,0,0,0,3,3,4],\n  #[27,2,14,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_78 : BoundedSquare 14 78 := by
  apply bounded_of_rows 7 78 w78
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w79 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,3,4],\n  #[40,0,11,0,0,0,3,3,4],\n  #[8,0,22,0,0,0,3,3,4],\n  #[52,0,7,0,0,0,3,3,4],\n  #[20,0,18,0,0,0,3,3,4],\n  #[64,0,3,0,0,0,3,3,4],\n  #[32,0,14,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_79 : BoundedSquare 14 79 := by
  apply bounded_of_rows 7 79 w79
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w120 : Array (Array ℕ) := #[#[114,0,0,0,0,0,1,3,4],\n  #[79,1,11,0,0,0,3,3,4],\n  #[44,2,22,0,0,0,3,3,4],\n  #[13,0,34,0,0,0,3,3,4],\n  #[95,2,5,0,0,0,3,3,4],\n  #[63,0,17,0,0,0,3,3,4],\n  #[29,1,28,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_120 : BoundedSquare 14 120 := by
  apply bounded_of_rows 7 120 w120
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w121 : Array (Array ℕ) := #[#[115,0,0,0,0,0,1,3,4],\n  #[80,1,11,0,0,0,3,3,4],\n  #[45,2,22,0,0,0,3,3,4],\n  #[14,0,34,0,0,0,3,3,4],\n  #[98,1,5,0,0,0,3,3,4],\n  #[63,2,16,0,0,0,3,3,4],\n  #[32,0,28,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_121 : BoundedSquare 14 121 := by
  apply bounded_of_rows 7 121 w121
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w246 : Array (Array ℕ) := #[#[240,0,0,0,0,0,1,3,4],\n  #[203,2,11,0,0,0,3,3,4],\n  #[169,1,23,0,0,0,3,3,4],\n  #[135,0,35,0,0,0,3,3,4],\n  #[98,2,46,0,0,0,3,3,4],\n  #[64,1,58,0,0,0,3,3,4],\n  #[31,0,70,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_246 : BoundedSquare 14 246 := by
  apply bounded_of_rows 7 246 w246
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def w247 : Array (Array ℕ) := #[#[241,0,0,0,0,0,1,3,4],\n  #[204,2,11,0,0,0,3,3,4],\n  #[170,1,23,0,0,0,3,3,4],\n  #[136,0,35,0,0,0,3,3,4],\n  #[99,2,46,0,0,0,3,3,4],\n  #[65,1,58,0,0,0,3,3,4],\n  #[32,0,70,0,0,0,3,1,1]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem square_247 : BoundedSquare 14 247 := by
  apply bounded_of_rows 7 247 w247
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

#print axioms square_27

end ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14

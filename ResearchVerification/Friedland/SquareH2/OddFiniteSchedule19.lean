import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w19 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,6],
  #[2,0,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[9,2,0,0,0,0,2,2,2],
  #[5,4,0,0,0,0,2,2,2],
  #[1,6,0,0,0,0,2,3,4],
  #[3,2,2,0,0,0,3,3,4],
  #[2,1,3,0,0,0,3,3,4],
  #[2,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 9 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w20 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,1,2],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 9 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w21 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,4],
  #[1,7,0,0,0,0,2,2,2],
  #[5,5,0,0,0,0,2,2,2],
  #[9,3,0,0,0,0,2,2,2],
  #[13,1,0,0,0,0,2,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 9 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w22 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,8],
  #[1,2,1,2,0,0,4,3,4],
  #[0,2,4,0,0,0,3,3,4],
  #[3,2,3,0,0,0,3,2,2],
  #[0,8,0,0,0,0,2,2,2],
  #[6,5,0,0,0,0,2,2,2],
  #[12,2,0,0,0,0,2,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 9 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w24 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,3,6],
  #[4,1,4,0,0,0,3,2,2],
  #[6,6,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[1,1,5,0,0,0,3,2,2],
  #[0,9,0,0,0,0,2,2,2],
  #[13,2,0,0,0,0,2,3,4],
  #[0,0,6,0,0,0,3,3,4],
  #[6,2,3,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 9 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w25 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,8],
  #[0,2,1,3,0,0,4,3,4],
  #[3,2,4,0,0,0,3,2,2],
  #[9,5,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[4,0,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[5,0,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 9 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w26 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,2,4],
  #[2,9,0,0,0,0,2,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[4,2,4,0,0,0,3,2,2],
  #[13,3,0,0,0,0,2,3,4],
  #[1,2,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,3,4],
  #[0,0,7,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 9 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w27 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,6],
  #[0,2,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 9 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w28 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,2,4],
  #[11,5,0,0,0,0,2,3,4],
  #[3,2,5,0,0,0,3,2,2],
  #[17,2,0,0,0,0,2,3,4],
  #[6,2,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,3,4],
  #[10,0,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,3,4],
  #[11,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 9 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,3,6],
  #[4,2,5,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,3,4],
  #[0,1,7,0,0,0,3,2,2],
  #[12,5,0,0,0,0,2,3,4],
  #[6,1,5,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,2,2],
  #[2,11,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 9 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,2,4],
  #[21,1,0,0,0,0,2,3,4],
  #[10,2,3,0,0,0,3,3,4],
  #[3,0,7,0,0,0,3,2,2],
  #[19,2,0,0,0,0,2,3,4],
  #[11,0,4,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,3,4],
  #[20,0,1,0,0,0,3,3,4],
  #[11,1,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 9 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w31 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,3,6],
  #[8,2,4,0,0,0,3,3,4],
  #[0,2,7,0,0,0,3,2,2],
  #[20,2,0,0,0,0,2,2,2],
  #[2,11,0,0,0,0,2,3,4],
  #[3,2,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[8,0,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 9 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,8],
  #[5,1,1,4,0,0,4,2,2],
  #[15,5,0,0,0,0,2,2,2],
  #[0,13,0,0,0,0,2,1,1],
  #[25,0,0,0,0,0,1,2,2],
  #[9,8,0,0,0,0,2,3,4],
  #[8,1,5,0,0,0,3,3,4],
  #[2,0,8,0,0,0,3,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 9 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,2,4],
  #[4,11,0,0,0,0,2,3,4],
  #[8,0,6,0,0,0,3,3,4],
  #[1,1,8,0,0,0,3,1,1],
  #[26,0,0,0,0,0,1,2,2],
  #[12,7,0,0,0,0,2,3,4],
  #[10,2,4,0,0,0,3,3,4],
  #[6,0,7,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 9 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,3,6],
  #[0,2,8,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[15,6,0,0,0,0,2,2,2],
  #[3,12,0,0,0,0,2,3,4],
  #[9,0,6,0,0,0,3,3,4],
  #[4,0,8,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 9 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,2,4],
  #[12,8,0,0,0,0,2,2,2],
  #[2,13,0,0,0,0,2,3,4],
  #[10,0,6,0,0,0,3,3,4],
  #[3,2,7,0,0,0,3,3,4],
  #[0,1,9,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,2,2],
  #[18,5,0,0,0,0,2,2,2],
  #[9,10,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 9 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,6],
  #[5,0,8,0,0,0,3,3,4],
  #[1,1,9,0,0,0,3,1,1],
  #[29,0,0,0,0,0,1,2,2],
  #[21,4,0,0,0,0,2,2,2],
  #[13,8,0,0,0,0,2,2,2],
  #[5,12,0,0,0,0,2,3,4],
  #[12,1,5,0,0,0,3,3,4],
  #[8,2,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 9 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,3,6],
  #[23,2,1,0,0,0,3,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[19,2,1,1,0,0,4,4,6],
  #[18,2,0,2,0,0,4,4,6],
  #[15,2,1,2,0,0,4,4,6],
  #[14,2,0,3,0,0,4,4,6],
  #[11,2,1,3,0,0,4,3,4],
  #[3,2,8,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 9 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,4,8],
  #[21,0,0,3,0,0,4,4,6],
  #[18,2,1,2,0,0,4,4,6],
  #[20,1,1,2,0,0,4,4,6],
  #[22,0,1,2,0,0,4,4,6],
  #[21,2,0,2,0,0,4,4,6],
  #[23,1,0,2,0,0,4,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[23,2,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 9 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,5,10],
  #[13,1,0,1,3,0,5,4,6],
  #[7,2,1,5,0,0,4,4,6],
  #[11,0,1,5,0,0,4,4,6],
  #[12,1,0,5,0,0,4,4,6],
  #[11,2,1,4,0,0,4,4,6],
  #[15,0,1,4,0,0,4,4,6],
  #[16,1,0,4,0,0,4,4,6],
  #[16,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 9 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,2,4],
  #[3,16,0,0,0,0,2,2,2],
  #[9,13,0,0,0,0,2,2,2],
  #[15,10,0,0,0,0,2,2,2],
  #[21,7,0,0,0,0,2,2,2],
  #[27,4,0,0,0,0,2,2,2],
  #[33,1,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,1,1],
  #[35,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 9 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,5,10],
  #[18,1,1,0,3,0,5,4,6],
  #[19,0,1,4,0,0,4,4,6],
  #[22,2,0,3,0,0,4,4,6],
  #[28,1,0,2,0,0,4,4,6],
  #[33,0,0,1,0,0,4,4,6],
  #[8,1,0,7,0,0,4,4,6],
  #[14,0,0,6,0,0,4,4,6],
  #[16,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 9 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w46 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,5,10],
  #[32,1,0,0,1,0,5,3,4],
  #[35,0,1,0,0,0,3,4,6],
  #[10,1,1,6,0,0,4,4,6],
  #[15,2,0,5,0,0,4,4,6],
  #[23,0,0,4,0,0,4,4,6],
  #[26,1,1,2,0,0,4,4,6],
  #[30,2,0,1,0,0,4,4,6],
  #[9,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 9 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w49 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,5,10],
  #[27,0,0,0,3,0,5,4,6],
  #[30,0,0,3,0,0,4,4,6],
  #[37,0,0,1,0,0,4,4,6],
  #[14,0,0,7,0,0,4,4,6],
  #[22,0,0,5,0,0,4,4,6],
  #[30,0,0,3,0,0,4,4,6],
  #[37,0,0,1,0,0,4,4,6],
  #[15,0,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 9 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w50 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,3,6],
  #[35,2,1,0,0,0,3,4,6],
  #[12,2,1,6,0,0,4,4,6],
  #[22,1,1,4,0,0,4,4,6],
  #[32,0,1,2,0,0,4,2,2],
  #[38,2,0,0,0,0,2,4,6],
  #[15,2,0,6,0,0,4,4,6],
  #[25,1,0,4,0,0,4,4,6],
  #[35,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 9 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,5,10],
  #[30,1,0,1,2,0,5,4,6],
  #[36,1,1,1,0,0,4,4,6],
  #[15,0,1,7,0,0,4,4,6],
  #[25,1,1,4,0,0,4,4,6],
  #[34,2,1,1,0,0,4,4,6],
  #[13,1,1,7,0,0,4,4,6],
  #[23,2,1,4,0,0,4,4,6],
  #[38,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 9 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,5,10],
  #[22,1,0,0,5,0,5,4,6],
  #[29,0,0,5,0,0,4,4,6],
  #[41,0,1,1,0,0,4,4,6],
  #[19,1,0,7,0,0,4,4,6],
  #[32,1,1,3,0,0,4,2,2],
  #[46,1,0,0,0,0,2,4,6],
  #[22,2,1,5,0,0,4,4,6],
  #[37,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 9 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w59 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,5,10],
  #[39,1,0,0,2,0,5,4,6],
  #[16,0,0,9,0,0,4,4,6],
  #[29,2,1,4,0,0,4,3,4],
  #[46,1,1,0,0,0,3,4,6],
  #[26,1,0,6,0,0,4,4,6],
  #[43,0,0,2,0,0,4,4,6],
  #[21,0,1,7,0,0,4,4,6],
  #[36,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 9 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w62 : Array (Array ℕ) := #[#[81,0,0,0,0,0,1,5,10],
  #[28,0,0,3,3,0,5,4,6],
  #[40,1,0,3,0,0,4,4,6],
  #[20,0,1,8,0,0,4,4,6],
  #[37,1,1,3,0,0,4,4,6],
  #[19,0,0,9,0,0,4,4,6],
  #[36,1,0,4,0,0,4,4,6],
  #[16,0,1,9,0,0,4,4,6],
  #[34,1,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 9 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w67 : Array (Array ℕ) := #[#[89,0,0,0,0,0,1,4,8],
  #[51,0,0,2,0,0,4,4,6],
  #[32,0,0,7,0,0,4,4,6],
  #[55,0,0,1,0,0,4,4,6],
  #[36,0,0,6,0,0,4,1,1],
  #[59,0,0,0,0,0,1,4,6],
  #[39,0,0,5,0,0,4,4,6],
  #[20,0,0,10,0,0,4,4,6],
  #[44,0,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 9 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w70 : Array (Array ℕ) := #[#[93,0,0,0,0,0,1,5,10],
  #[38,1,1,0,4,0,5,3,4],
  #[57,1,1,0,0,0,3,4,6],
  #[39,0,1,5,0,0,4,4,6],
  #[19,2,0,10,0,0,4,4,6],
  #[45,1,1,3,0,0,4,4,6],
  #[28,0,1,8,0,0,4,4,6],
  #[51,2,1,1,0,0,4,4,6],
  #[34,1,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 9 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w75 : Array (Array ℕ) := #[#[101,0,0,0,0,0,1,3,6],
  #[62,1,1,0,0,0,3,4,6],
  #[45,1,0,5,0,0,4,4,6],
  #[27,1,1,9,0,0,4,4,6],
  #[56,2,1,1,0,0,4,4,6],
  #[39,2,0,6,0,0,4,4,6],
  #[21,2,1,10,0,0,4,4,6],
  #[55,0,0,3,0,0,4,4,6],
  #[37,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 9 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w82 : Array (Array ℕ) := #[#[111,0,0,0,0,0,1,5,10],
  #[55,0,0,1,3,0,5,4,6],
  #[35,0,0,10,0,0,4,3,4],
  #[71,0,1,0,0,0,3,4,6],
  #[55,0,1,4,0,0,4,4,6],
  #[39,0,1,8,0,0,4,4,6],
  #[24,0,1,12,0,0,4,4,6],
  #[62,0,0,3,0,0,4,4,6],
  #[47,0,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 9 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w87 : Array (Array ℕ) := #[#[118,0,0,0,0,0,1,5,10],
  #[41,0,0,1,7,0,5,4,6],
  #[71,0,0,2,0,0,4,4,6],
  #[54,1,1,5,0,0,4,4,6],
  #[39,2,0,9,0,0,4,4,6],
  #[28,0,0,13,0,0,4,4,6],
  #[67,2,0,2,0,0,4,4,6],
  #[55,0,0,6,0,0,4,4,6],
  #[39,1,1,9,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_87 : Valid 9 87 (by decide) w87 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w94 : Array (Array ℕ) := #[#[129,0,0,0,0,0,1,5,10],
  #[69,0,1,1,2,0,5,4,6],
  #[54,0,0,8,0,0,4,4,6],
  #[40,1,0,11,0,0,4,4,6],
  #[27,2,0,14,0,0,4,4,6],
  #[78,0,0,2,0,0,4,4,6],
  #[64,1,0,5,0,0,4,4,6],
  #[50,2,0,8,0,0,4,4,6],
  #[40,0,1,11,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 9 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w103 : Array (Array ℕ) := #[#[142,0,0,0,0,0,1,5,10],
  #[55,1,1,0,7,0,5,4,6],
  #[33,2,1,14,0,0,4,2,2],
  #[91,2,0,0,0,0,2,4,6],
  #[80,2,1,2,0,0,4,4,6],
  #[71,2,0,5,0,0,4,4,6],
  #[60,2,1,7,0,0,4,4,6],
  #[51,2,0,10,0,0,4,4,6],
  #[41,2,1,12,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_103 : Valid 9 103 (by decide) w103 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w112 : Array (Array ℕ) := #[#[156,0,0,0,0,0,1,5,10],
  #[93,1,0,1,1,0,5,4,6],
  #[83,1,1,4,0,0,4,4,6],
  #[77,0,1,6,0,0,4,4,6],
  #[68,2,0,8,0,0,4,4,6],
  #[62,1,0,10,0,0,4,4,6],
  #[56,0,0,12,0,0,4,4,6],
  #[45,2,1,13,0,0,4,4,6],
  #[40,1,1,15,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_112 : Valid 9 112 (by decide) w112 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w123 : Array (Array ℕ) := #[#[172,0,0,0,0,0,1,5,10],
  #[80,0,0,0,7,0,5,4,6],
  #[62,1,1,12,0,0,4,4,6],
  #[58,1,1,13,0,0,4,4,6],
  #[54,1,1,14,0,0,4,4,6],
  #[50,1,1,15,0,0,4,4,6],
  #[46,1,1,16,0,0,4,4,6],
  #[42,1,1,17,0,0,4,4,6],
  #[39,1,1,18,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_123 : Valid 9 123 (by decide) w123 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w136 : Array (Array ℕ) := #[#[192,0,0,0,0,0,1,1,2],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_136 : Valid 9 136 (by decide) w136 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w153 : Array (Array ℕ) := #[#[217,0,0,0,0,0,1,5,10],
  #[110,1,1,0,6,0,5,4,6],
  #[105,2,0,9,0,0,4,4,6],
  #[113,0,0,8,0,0,4,4,6],
  #[116,1,1,6,0,0,4,4,6],
  #[121,2,0,5,0,0,4,4,6],
  #[129,0,0,4,0,0,4,4,6],
  #[132,1,1,2,0,0,4,4,6],
  #[137,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_153 : Valid 9 153 (by decide) w153 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w176 : Array (Array ℕ) := #[#[251,0,0,0,0,0,1,5,10],
  #[92,1,0,1,14,0,5,4,6],
  #[80,2,0,21,0,0,4,4,6],
  #[94,1,0,18,0,0,4,4,6],
  #[108,0,0,15,0,0,4,4,6],
  #[117,2,1,11,0,0,4,4,6],
  #[131,1,1,8,0,0,4,4,6],
  #[145,0,1,5,0,0,4,4,6],
  #[156,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_176 : Valid 9 176 (by decide) w176 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w203 : Array (Array ℕ) := #[#[292,0,0,0,0,0,1,5,10],
  #[167,0,1,0,5,0,5,5,8],
  #[182,1,0,0,2,0,5,4,6],
  #[64,2,1,31,0,0,4,4,6],
  #[88,0,1,26,0,0,4,4,6],
  #[109,1,0,21,0,0,4,4,6],
  #[128,2,1,15,0,0,4,4,6],
  #[152,0,1,10,0,0,4,4,6],
  #[173,1,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_203 : Valid 9 203 (by decide) w203 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w242 : Array (Array ℕ) := #[#[350,0,0,0,0,0,1,5,10],
  #[148,0,1,2,15,0,5,4,6],
  #[158,0,0,19,0,0,4,5,8],
  #[201,0,1,0,6,0,5,4,6],
  #[225,0,0,2,0,0,4,4,6],
  #[97,1,1,33,0,0,4,4,6],
  #[132,1,0,25,0,0,4,4,6],
  #[165,1,1,16,0,0,4,5,8],
  #[207,0,1,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_242 : Valid 9 242 (by decide) w242 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w297 : Array (Array ℕ) := #[#[433,0,0,0,0,0,1,5,10],
  #[271,1,0,0,3,0,5,4,6],
  #[122,0,1,41,0,0,4,4,6],
  #[174,0,1,28,0,0,4,5,8],
  #[241,0,1,0,9,0,5,4,6],
  #[277,0,1,2,0,0,4,4,6],
  #[130,2,1,38,0,0,4,4,6],
  #[182,2,1,25,0,0,4,5,8],
  #[248,1,0,1,7,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_297 : Valid 9 297 (by decide) w297 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w384 : Array (Array ℕ) := #[#[563,0,0,0,0,0,1,5,10],
  #[273,0,0,2,19,0,5,5,8],
  #[333,1,0,0,8,0,5,4,6],
  #[146,1,0,57,0,0,4,4,6],
  #[228,0,0,37,0,0,4,5,8],
  #[323,1,0,0,10,0,5,4,6],
  #[133,0,1,60,0,0,4,4,6],
  #[212,2,0,40,0,0,4,5,8],
  #[314,1,0,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_384 : Valid 9 384 (by decide) w384 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w541 : Array (Array ℕ) := #[#[798,0,0,0,0,0,1,5,10],
  #[275,0,0,2,50,0,5,5,8],
  #[375,0,1,0,31,0,5,5,8],
  #[472,1,1,0,11,0,5,4,6],
  #[226,2,1,75,0,0,4,5,8],
  #[404,0,0,1,25,0,5,5,8],
  #[501,1,0,1,5,0,5,4,6],
  #[265,2,0,66,0,0,4,5,8],
  #[431,0,1,1,19,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_541 : Valid 9 541 (by decide) w541 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w908 : Array (Array ℕ) := #[#[1349,0,0,0,0,0,1,5,10],
  #[729,1,1,0,33,0,5,4,6],
  #[326,1,0,143,0,0,4,5,8],
  #[659,1,0,1,47,0,5,5,8],
  #[848,0,1,2,8,0,5,5,8],
  #[590,0,0,0,62,0,5,5,8],
  #[777,0,0,3,22,0,5,4,6],
  #[390,1,0,127,0,0,4,5,8],
  #[708,1,0,0,38,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_908 : Valid 9 908 (by decide) w908 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w2737 : Array (Array ℕ) := #[#[4092,0,0,0,0,0,1,5,10],
  #[1649,0,0,0,216,0,5,5,8],
  #[2293,1,1,0,86,0,5,5,8],
  #[1574,1,1,0,230,0,5,5,8],
  #[2221,0,0,3,99,0,5,5,8],
  #[1502,0,0,3,243,0,5,5,8],
  #[2150,0,0,2,114,0,5,4,6],
  #[1001,0,0,432,0,0,4,5,8],
  #[2080,0,0,1,129,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_2737 : Valid 9 2737 (by decide) w2737 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_19

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

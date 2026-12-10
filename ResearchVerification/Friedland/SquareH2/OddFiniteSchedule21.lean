import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w21 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,8],
  #[3,2,0,2,0,0,4,2,2],
  #[8,3,0,0,0,0,2,3,4],
  #[3,0,4,0,0,0,3,2,2],
  #[12,1,0,0,0,0,2,3,4],
  #[4,1,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[6,0,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[6,0,3,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 10 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w22 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,1,2],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[0,2,4,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[0,2,4,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[1,2,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 10 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w24 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[0,0,6,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[1,8,0,0,0,0,2,3,4],
  #[5,0,4,0,0,0,3,3,4],
  #[1,1,5,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[2,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 10 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w25 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,4],
  #[12,3,0,0,0,0,2,2,2],
  #[8,5,0,0,0,0,2,2,2],
  #[4,7,0,0,0,0,2,2,2],
  #[0,9,0,0,0,0,2,3,4],
  #[5,2,3,0,0,0,3,3,4],
  #[4,1,4,0,0,0,3,3,4],
  #[3,0,5,0,0,0,3,3,4],
  #[0,2,5,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 10 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w27 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,8],
  #[3,1,0,4,0,0,4,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 10 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w28 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,4],
  #[3,9,0,0,0,0,2,2,2],
  #[9,6,0,0,0,0,2,2,2],
  #[15,3,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 10 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,3,6],
  #[1,0,7,0,0,0,3,3,4],
  #[5,1,5,0,0,0,3,2,2],
  #[0,11,0,0,0,0,2,2,2],
  #[10,6,0,0,0,0,2,2,2],
  #[20,1,0,0,0,0,2,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 10 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,2,4],
  #[15,4,0,0,0,0,2,1,1],
  #[22,0,0,0,0,0,1,3,4],
  #[0,1,7,0,0,0,3,3,4],
  #[8,0,5,0,0,0,3,2,2],
  #[7,8,0,0,0,0,2,2,2],
  #[20,1,0,0,0,0,2,3,4],
  #[0,0,8,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,3,4],
  #[1,1,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 10 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w31 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,3,6],
  #[5,2,5,0,0,0,3,2,2],
  #[8,8,0,0,0,0,2,1,1],
  #[23,0,0,0,0,0,1,3,4],
  #[3,0,7,0,0,0,3,2,2],
  #[0,12,0,0,0,0,2,2,2],
  #[17,3,0,0,0,0,2,3,4],
  #[0,0,8,0,0,0,3,3,4],
  #[9,0,5,0,0,0,3,2,2],
  #[13,6,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 10 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,10],
  #[10,0,0,0,3,0,5,4,6],
  #[11,1,0,3,0,0,4,4,6],
  #[16,2,0,1,0,0,4,4,6],
  #[4,1,1,4,0,0,4,4,6],
  #[10,2,1,2,0,0,4,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[5,2,0,4,0,0,4,4,6],
  #[14,0,1,2,0,0,4,3,4],
  #[21,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 10 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,10],
  #[17,0,1,0,1,0,5,4,6],
  #[2,2,0,5,0,0,4,4,6],
  #[12,1,0,3,0,0,4,4,6],
  #[21,0,0,1,0,0,4,4,6],
  #[8,1,0,4,0,0,4,4,6],
  #[17,0,0,2,0,0,4,4,6],
  #[4,1,0,5,0,0,4,4,6],
  #[14,0,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 10 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,10],
  #[11,1,0,1,2,0,5,4,6],
  #[18,0,0,2,0,0,4,4,6],
  #[7,0,0,5,0,0,4,4,6],
  #[16,0,1,2,0,0,4,1,1],
  #[26,0,0,0,0,0,1,4,6],
  #[15,0,0,3,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[12,0,1,3,0,0,4,4,6],
  #[24,0,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 10 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,8],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[22,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 10 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,10],
  #[14,1,1,0,2,0,5,3,4],
  #[21,2,1,0,0,0,3,4,6],
  #[14,0,1,3,0,0,4,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[4,1,1,5,0,0,4,4,6],
  #[17,0,1,2,0,0,4,4,6],
  #[7,1,0,5,0,0,4,4,6],
  #[22,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 10 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,3,6],
  #[22,2,1,0,0,0,3,4,6],
  #[13,2,0,3,0,0,4,4,6],
  #[3,2,1,5,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[7,2,1,4,0,0,4,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[11,2,1,3,0,0,4,2,2],
  #[25,2,0,0,0,0,2,4,6],
  #[16,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 10 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,5,10],
  #[18,1,0,0,2,0,5,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[22,0,0,2,0,0,4,4,6],
  #[11,2,0,4,0,0,4,3,4],
  #[27,0,1,0,0,0,3,4,6],
  #[15,2,1,2,0,0,4,4,6],
  #[9,1,0,5,0,0,4,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[15,1,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 10 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,2,4],
  #[29,1,0,0,0,0,2,4,6],
  #[19,2,0,2,0,0,4,4,6],
  #[13,0,1,4,0,0,4,2,2],
  #[27,2,0,0,0,0,2,4,6],
  #[20,0,1,2,0,0,4,4,6],
  #[11,1,1,4,0,0,4,3,4],
  #[28,0,1,0,0,0,3,4,6],
  #[18,1,1,2,0,0,4,4,6],
  #[10,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 10 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[23,0,1,0,0,1,6,4,6],
  #[13,0,0,5,0,0,4,3,4],
  #[29,0,1,0,0,0,3,4,6],
  #[21,0,1,2,0,0,4,4,6],
  #[14,0,1,4,0,0,4,1,1],
  #[32,0,0,0,0,0,1,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[16,0,0,4,0,0,4,4,6],
  #[10,0,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 10 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,5,10],
  #[13,1,0,1,3,0,5,4,6],
  #[25,2,0,1,0,0,4,4,6],
  #[19,1,0,3,0,0,4,4,6],
  #[14,0,0,5,0,0,4,2,2],
  #[31,1,0,0,0,0,2,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[14,2,1,3,0,0,4,4,6],
  #[9,1,1,5,0,0,4,3,4],
  #[27,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 10 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[28,0,0,0,0,1,6,4,6],
  #[16,1,0,4,0,0,4,4,6],
  #[8,2,1,5,0,0,4,3,4],
  #[29,1,1,0,0,0,3,4,6],
  #[22,2,0,2,0,0,4,4,6],
  #[18,0,0,4,0,0,4,4,6],
  #[10,1,1,5,0,0,4,3,4],
  #[31,0,1,0,0,0,3,4,6],
  #[25,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 10 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w43 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,10],
  #[15,0,1,2,2,0,5,2,2],
  #[31,2,0,0,0,0,2,4,6],
  #[24,2,1,1,0,0,4,4,6],
  #[19,2,0,3,0,0,4,4,6],
  #[12,2,1,4,0,0,4,4,6],
  #[8,2,0,6,0,0,4,3,4],
  #[28,2,1,0,0,0,3,4,6],
  #[23,2,0,2,0,0,4,4,6],
  #[17,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 10 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w44 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,4,8],
  #[28,0,0,2,0,0,4,4,6],
  #[20,2,0,3,0,0,4,4,6],
  #[15,1,1,4,0,0,4,4,6],
  #[13,0,0,6,0,0,4,2,2],
  #[34,1,0,0,0,0,2,4,6],
  #[29,0,1,1,0,0,4,4,6],
  #[21,2,1,2,0,0,4,4,6],
  #[18,1,0,4,0,0,4,4,6],
  #[14,0,1,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 10 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w47 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,5,10],
  #[22,0,1,1,2,0,5,4,6],
  #[16,0,1,5,0,0,4,4,6],
  #[13,1,0,6,0,0,4,4,6],
  #[8,2,1,6,0,0,4,4,6],
  #[9,0,1,7,0,0,4,3,4],
  #[36,0,1,0,0,0,3,4,6],
  #[33,1,0,1,0,0,4,4,6],
  #[28,2,1,1,0,0,4,4,6],
  #[29,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 10 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w48 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,3,6],
  #[33,2,1,0,0,0,3,4,6],
  #[32,2,0,1,0,0,4,4,6],
  #[29,2,1,1,0,0,4,4,6],
  #[28,2,0,2,0,0,4,4,6],
  #[25,2,1,2,0,0,4,4,6],
  #[24,2,0,3,0,0,4,4,6],
  #[21,2,1,3,0,0,4,4,6],
  #[20,2,0,4,0,0,4,4,6],
  #[18,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 10 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w49 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,6,12],
  #[27,0,0,2,0,1,6,4,6],
  #[18,2,1,4,0,0,4,4,6],
  #[19,1,0,5,0,0,4,4,6],
  #[18,0,1,5,0,0,4,4,6],
  #[14,2,1,5,0,0,4,4,6],
  #[15,1,0,6,0,0,4,4,6],
  #[14,0,1,6,0,0,4,4,6],
  #[10,2,1,6,0,0,4,4,6],
  #[12,1,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 10 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w52 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,5,10],
  #[17,0,0,3,3,0,5,4,6],
  #[11,1,1,7,0,0,4,4,6],
  #[12,2,0,7,0,0,4,4,6],
  #[16,0,0,7,0,0,4,4,6],
  #[15,1,1,6,0,0,4,4,6],
  #[16,2,0,6,0,0,4,4,6],
  #[20,0,0,6,0,0,4,4,6],
  #[19,1,1,5,0,0,4,4,6],
  #[21,2,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 10 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[33,1,0,1,0,1,6,4,6],
  #[31,1,0,3,0,0,4,4,6],
  #[32,1,1,2,0,0,4,4,6],
  #[35,1,0,2,0,0,4,4,6],
  #[36,1,1,1,0,0,4,4,6],
  #[39,1,0,1,0,0,4,3,4],
  #[40,1,1,0,0,0,3,2,2],
  #[42,1,0,0,0,0,2,4,6],
  #[10,2,0,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 10 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,6,12],
  #[30,0,0,0,0,3,6,4,6],
  #[20,2,0,6,0,0,4,4,6],
  #[26,1,0,5,0,0,4,4,6],
  #[32,0,0,4,0,0,4,4,6],
  #[33,2,1,2,0,0,4,4,6],
  #[39,1,1,1,0,0,4,3,4],
  #[44,0,1,0,0,0,3,4,6],
  #[13,0,1,8,0,0,4,4,6],
  #[17,2,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 10 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w57 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[41,1,0,0,0,1,6,4,6],
  #[41,2,0,1,0,0,4,1,1],
  #[48,0,0,0,0,0,1,4,6],
  #[17,0,0,8,0,0,4,4,6],
  #[20,1,1,6,0,0,4,4,6],
  #[25,2,0,5,0,0,4,4,6],
  #[33,0,0,4,0,0,4,4,6],
  #[36,1,1,2,0,0,4,4,6],
  #[41,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 10 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w60 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,6,12],
  #[33,1,0,0,1,2,6,4,6],
  #[29,2,1,4,0,0,4,4,6],
  #[37,2,1,2,0,0,4,3,4],
  #[44,2,1,0,0,0,3,4,6],
  #[15,1,1,8,0,0,4,4,6],
  #[23,1,1,6,0,0,4,4,6],
  #[31,1,1,4,0,0,4,4,6],
  #[39,1,1,2,0,0,4,3,4],
  #[47,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 10 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w63 : Array (Array ℕ) := #[#[82,0,0,0,0,0,1,4,8],
  #[48,1,0,1,0,0,4,4,6],
  #[16,2,1,8,0,0,4,4,6],
  #[29,1,0,6,0,0,4,4,6],
  #[40,0,1,3,0,0,4,3,4],
  #[47,2,1,0,0,0,3,4,6],
  #[20,0,1,8,0,0,4,4,6],
  #[28,2,1,5,0,0,4,4,6],
  #[41,1,0,3,0,0,4,3,4],
  #[52,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 10 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w66 : Array (Array ℕ) := #[#[86,0,0,0,0,0,1,6,12],
  #[42,0,0,0,2,1,6,4,6],
  #[46,0,1,2,0,0,4,4,6],
  #[18,0,0,10,0,0,4,4,6],
  #[29,1,1,6,0,0,4,4,6],
  #[42,2,0,3,0,0,4,1,1],
  #[57,0,0,0,0,0,1,4,6],
  #[27,0,1,7,0,0,4,4,6],
  #[40,1,0,4,0,0,4,3,4],
  #[51,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 10 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w69 : Array (Array ℕ) := #[#[90,0,0,0,0,0,1,5,10],
  #[27,0,0,1,6,0,5,4,6],
  #[33,0,0,7,0,0,4,4,6],
  #[48,0,0,3,0,0,4,4,6],
  #[17,2,0,10,0,0,4,4,6],
  #[33,2,0,6,0,0,4,4,6],
  #[48,2,0,2,0,0,4,4,6],
  #[20,1,1,9,0,0,4,4,6],
  #[36,1,1,5,0,0,4,5,8],
  #[56,0,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 10 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w72 : Array (Array ℕ) := #[#[95,0,0,0,0,0,1,6,12],
  #[48,1,1,0,1,1,6,2,2],
  #[61,1,0,0,0,0,2,4,6],
  #[32,2,0,7,0,0,4,5,8],
  #[54,0,0,1,1,0,5,4,6],
  #[21,2,1,9,0,0,4,4,6],
  #[42,1,0,5,0,0,4,3,4],
  #[60,0,1,0,0,0,3,4,6],
  #[31,1,1,7,0,0,4,4,6],
  #[52,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_72 : Valid 10 72 (by decide) w72 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w75 : Array (Array ℕ) := #[#[99,0,0,0,0,0,1,6,12],
  #[40,0,1,0,0,4,6,4,6],
  #[44,1,0,5,0,0,4,4,6],
  #[17,1,0,12,0,0,4,4,6],
  #[36,2,1,6,0,0,4,4,6],
  #[59,0,1,1,0,0,4,4,6],
  #[32,0,1,8,0,0,4,5,8],
  #[54,0,1,1,1,0,5,4,6],
  #[25,1,0,10,0,0,4,4,6],
  #[44,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 10 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w80 : Array (Array ℕ) := #[#[107,0,0,0,0,0,1,6,12],
  #[61,0,0,1,0,1,6,4,6],
  #[30,1,0,10,0,0,4,5,8],
  #[58,0,0,2,1,0,5,4,6],
  #[28,2,0,10,0,0,4,5,8],
  #[58,0,1,0,2,0,5,4,6],
  #[29,0,1,10,0,0,4,5,8],
  #[56,1,1,0,2,0,5,4,6],
  #[27,1,1,10,0,0,4,5,8],
  #[56,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_80 : Valid 10 80 (by decide) w80 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w83 : Array (Array ℕ) := #[#[111,0,0,0,0,0,1,6,12],
  #[47,1,1,0,1,3,6,5,8],
  #[65,0,0,1,1,0,5,4,6],
  #[37,1,0,9,0,0,4,4,6],
  #[66,0,0,2,0,0,4,4,6],
  #[40,0,1,8,0,0,4,4,6],
  #[66,2,0,1,0,0,4,4,6],
  #[40,2,1,7,0,0,4,3,4],
  #[69,1,1,0,0,0,3,4,6],
  #[45,1,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_83 : Valid 10 83 (by decide) w83 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w88 : Array (Array ℕ) := #[#[119,0,0,0,0,0,1,4,8],
  #[71,0,0,2,0,0,4,5,8],
  #[52,0,1,1,4,0,5,4,6],
  #[20,2,0,14,0,0,4,5,8],
  #[60,0,0,1,3,0,5,4,6],
  #[30,1,0,12,0,0,4,5,8],
  #[66,0,1,0,2,0,5,4,6],
  #[40,0,0,10,0,0,4,5,8],
  #[74,0,0,0,1,0,5,5,8],
  #[54,1,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_88 : Valid 10 88 (by decide) w88 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w93 : Array (Array ℕ) := #[#[126,0,0,0,0,0,1,6,12],
  #[59,0,1,0,2,2,6,4,6],
  #[24,1,1,14,0,0,4,5,8],
  #[67,1,0,0,3,0,5,5,8],
  #[51,0,0,1,6,0,5,4,6],
  #[77,0,1,1,0,0,4,5,8],
  #[59,1,1,0,4,0,5,4,6],
  #[31,1,0,13,0,0,4,5,8],
  #[71,0,0,2,1,0,5,5,8],
  #[54,1,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_93 : Valid 10 93 (by decide) w93 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w100 : Array (Array ℕ) := #[#[136,0,0,0,0,0,1,6,12],
  #[49,0,1,0,2,5,6,5,8],
  #[74,1,0,0,3,0,5,5,8],
  #[58,0,1,0,6,0,5,4,6],
  #[25,2,1,15,0,0,4,5,8],
  #[74,0,0,3,1,0,5,5,8],
  #[61,0,0,0,6,0,5,4,6],
  #[28,2,0,15,0,0,4,5,8],
  #[75,0,1,2,1,0,5,5,8],
  #[61,1,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_100 : Valid 10 100 (by decide) w100 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w107 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,6,12],
  #[76,1,1,0,1,2,6,5,8],
  #[60,0,1,0,7,0,5,5,8],
  #[46,0,0,2,9,0,5,5,8],
  #[82,0,1,2,1,0,5,5,8],
  #[68,1,1,0,5,0,5,5,8],
  #[56,0,1,0,8,0,5,4,6],
  #[94,0,0,1,0,0,4,5,8],
  #[77,0,1,2,2,0,5,5,8],
  #[64,1,1,0,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_107 : Valid 10 107 (by decide) w107 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w114 : Array (Array ℕ) := #[#[157,0,0,0,0,0,1,6,12],
  #[66,0,0,1,0,6,6,4,6],
  #[98,0,1,1,0,0,4,5,8],
  #[84,0,1,2,2,0,5,5,8],
  #[73,1,0,0,6,0,5,5,8],
  #[59,1,0,1,8,0,5,5,8],
  #[48,0,1,0,11,0,5,5,8],
  #[91,0,0,1,2,0,5,5,8],
  #[77,0,0,2,4,0,5,5,8],
  #[64,0,0,3,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_114 : Valid 10 114 (by decide) w114 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w123 : Array (Array ℕ) := #[#[171,0,0,0,0,0,1,6,12],
  #[99,0,1,0,0,2,6,5,8],
  #[83,0,1,2,4,0,5,5,8],
  #[73,1,0,1,7,0,5,5,8],
  #[62,0,1,1,9,0,5,5,8],
  #[53,1,0,0,12,0,5,5,8],
  #[102,1,0,0,2,0,5,5,8],
  #[91,0,1,0,4,0,5,5,8],
  #[78,0,1,2,5,0,5,5,8],
  #[69,1,0,1,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_123 : Valid 10 123 (by decide) w123 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w132 : Array (Array ℕ) := #[#[184,0,0,0,0,0,1,6,12],
  #[84,0,1,0,0,6,6,5,8],
  #[66,1,0,0,11,0,5,5,8],
  #[57,0,1,1,12,0,5,5,8],
  #[114,0,0,1,1,0,5,5,8],
  #[103,1,1,0,3,0,5,5,8],
  #[95,0,0,2,4,0,5,5,8],
  #[88,0,0,0,7,0,5,5,8],
  #[76,0,0,3,7,0,5,5,8],
  #[70,0,0,1,10,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_132 : Valid 10 132 (by decide) w132 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w143 : Array (Array ℕ) := #[#[201,0,0,0,0,0,1,5,10],
  #[124,0,0,0,2,0,5,5,8],
  #[116,0,1,0,3,0,5,5,8],
  #[110,0,0,1,4,0,5,5,8],
  #[102,0,1,1,5,0,5,5,8],
  #[96,0,0,2,6,0,5,5,8],
  #[88,0,1,2,7,0,5,5,8],
  #[82,0,0,3,8,0,5,5,8],
  #[77,1,0,0,11,0,5,5,8],
  #[70,1,1,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_143 : Valid 10 143 (by decide) w143 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w156 : Array (Array ℕ) := #[#[220,0,0,0,0,0,1,6,12],
  #[109,0,1,0,1,5,6,5,8],
  #[96,0,1,2,8,0,5,5,8],
  #[94,0,0,2,9,0,5,5,8],
  #[90,0,1,1,10,0,5,5,8],
  #[88,0,0,1,11,0,5,5,8],
  #[84,0,1,0,12,0,5,5,8],
  #[82,0,0,0,13,0,5,5,8],
  #[76,1,0,1,13,0,5,5,8],
  #[73,1,1,0,14,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_156 : Valid 10 156 (by decide) w156 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w171 : Array (Array ℕ) := #[#[243,0,0,0,0,0,1,1,2],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_171 : Valid 10 171 (by decide) w171 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w190 : Array (Array ℕ) := #[#[271,0,0,0,0,0,1,6,12],
  #[147,0,0,1,0,5,6,5,8],
  #[143,0,0,2,6,0,5,5,8],
  #[148,0,1,0,6,0,5,5,8],
  #[151,1,1,0,5,0,5,5,8],
  #[155,0,1,2,3,0,5,5,8],
  #[162,0,0,1,3,0,5,5,8],
  #[165,1,0,1,2,0,5,4,6],
  #[169,0,0,3,0,0,4,4,6],
  #[174,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_190 : Valid 10 190 (by decide) w190 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w215 : Array (Array ℕ) := #[#[308,0,0,0,0,0,1,6,12],
  #[131,0,1,0,0,12,6,5,8],
  #[123,0,0,2,15,0,5,5,8],
  #[134,1,0,0,14,0,5,5,8],
  #[146,0,0,0,12,0,5,5,8],
  #[154,0,1,1,9,0,5,5,8],
  #[164,0,0,3,6,0,5,5,8],
  #[175,1,0,1,5,0,5,5,8],
  #[187,0,0,1,3,0,5,4,6],
  #[195,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_215 : Valid 10 215 (by decide) w215 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w244 : Array (Array ℕ) := #[#[352,0,0,0,0,0,1,6,12],
  #[204,0,1,1,0,4,6,5,8],
  #[214,1,1,0,3,0,5,5,8],
  #[112,0,0,2,23,0,5,5,8],
  #[129,1,0,1,20,0,5,5,8],
  #[147,0,0,2,16,0,5,5,8],
  #[164,1,0,1,13,0,5,5,8],
  #[182,0,0,2,9,0,5,5,8],
  #[199,1,0,1,6,0,5,5,8],
  #[217,0,0,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_244 : Valid 10 244 (by decide) w244 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w283 : Array (Array ℕ) := #[#[410,0,0,0,0,0,1,6,12],
  #[192,0,0,1,0,13,6,5,8],
  #[198,1,0,1,14,0,5,5,8],
  #[226,0,1,0,9,0,5,5,8],
  #[251,0,1,1,3,0,5,5,8],
  #[138,1,0,1,26,0,5,5,8],
  #[166,0,1,0,21,0,5,5,8],
  #[192,0,1,1,15,0,5,5,8],
  #[218,0,1,2,9,0,5,5,8],
  #[247,1,0,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_283 : Valid 10 283 (by decide) w283 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w336 : Array (Array ℕ) := #[#[490,0,0,0,0,0,1,6,12],
  #[305,0,1,0,0,3,6,5,8],
  #[174,0,1,0,30,0,5,5,8],
  #[214,0,1,0,22,0,5,5,8],
  #[254,0,1,0,14,0,5,5,8],
  #[293,0,1,0,6,0,5,5,8],
  #[165,0,0,3,30,0,5,5,8],
  #[205,0,0,3,22,0,5,5,8],
  #[245,0,0,3,14,0,5,5,8],
  #[285,0,0,3,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_336 : Valid 10 336 (by decide) w336 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w413 : Array (Array ℕ) := #[#[605,0,0,0,0,0,1,6,12],
  #[309,0,0,0,1,15,6,5,8],
  #[342,1,0,1,11,0,5,5,8],
  #[197,1,0,0,41,0,5,5,8],
  #[256,0,1,0,29,0,5,5,8],
  #[313,0,1,2,16,0,5,5,8],
  #[372,1,0,1,5,0,5,5,8],
  #[227,1,0,0,35,0,5,5,8],
  #[286,0,1,0,23,0,5,5,8],
  #[343,0,1,2,10,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_413 : Valid 10 413 (by decide) w413 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w532 : Array (Array ℕ) := #[#[784,0,0,0,0,0,1,1,2],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_532 : Valid 10 532 (by decide) w532 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w749 : Array (Array ℕ) := #[#[1109,0,0,0,0,0,1,6,12],
  #[610,0,0,1,0,21,6,5,8],
  #[720,0,0,1,3,0,5,5,8],
  #[488,0,1,1,49,0,5,5,8],
  #[629,1,1,0,21,0,5,5,8],
  #[399,1,0,1,67,0,5,5,8],
  #[542,0,0,2,38,0,5,5,8],
  #[683,1,0,1,10,0,5,5,8],
  #[455,0,0,0,57,0,5,5,8],
  #[594,0,1,2,27,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_749 : Valid 10 749 (by decide) w749 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1254 : Array (Array ℕ) := #[#[1866,0,0,0,0,0,1,6,12],
  #[812,0,1,1,0,71,6,5,8],
  #[974,1,0,1,53,0,5,1,1],
  #[1244,0,0,0,0,0,1,5,8],
  #[886,0,0,1,71,0,5,5,8],
  #[1152,0,1,1,17,0,5,5,8],
  #[794,0,1,2,88,0,5,5,8],
  #[1062,0,0,3,34,0,5,5,8],
  #[705,1,1,0,107,0,5,5,8],
  #[974,1,0,1,53,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1254 : Valid 10 1254 (by decide) w1254 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w3781 : Array (Array ℕ) := #[#[5657,0,0,0,0,0,1,6,12],
  #[3339,0,0,0,0,72,6,5,8],
  #[2242,0,0,0,306,0,5,5,8],
  #[3141,0,0,0,126,0,5,5,8],
  #[2152,0,0,0,324,0,5,5,8],
  #[3051,0,0,0,144,0,5,5,8],
  #[2062,0,0,0,342,0,5,5,8],
  #[2961,0,0,0,162,0,5,5,8],
  #[1972,0,0,0,360,0,5,5,8],
  #[2872,0,0,0,180,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_3781 : Valid 10 3781 (by decide) w3781 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_21

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

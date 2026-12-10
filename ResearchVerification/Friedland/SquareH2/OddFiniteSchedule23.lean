import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w25 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,2,4],
  #[0,9,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,2,2],
  #[9,4,0,0,0,0,2,3,4],
  #[0,0,6,0,0,0,3,2,2],
  #[2,8,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,2,2],
  #[9,4,0,0,0,0,2,3,4],
  #[1,0,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 11 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w27 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,6],
  #[14,1,1,0,0,0,3,4,6],
  #[8,0,1,2,0,0,4,4,6],
  #[0,2,0,4,0,0,4,4,6],
  #[8,2,1,1,0,0,4,4,6],
  #[3,1,1,3,0,0,4,4,6],
  #[13,1,0,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[7,2,0,2,0,0,4,4,6],
  #[3,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 11 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w28 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,10],
  #[10,1,1,0,1,0,5,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[8,2,0,2,0,0,4,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[8,2,0,2,0,0,4,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[10,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 11 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,6,12],
  #[9,1,0,0,1,1,6,4,6],
  #[17,0,0,1,0,0,4,4,6],
  #[9,2,0,2,0,0,4,4,6],
  #[5,1,1,3,0,0,4,2,2],
  #[17,2,0,0,0,0,2,4,6],
  #[12,1,1,1,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[2,2,0,4,0,0,4,4,6],
  #[17,0,0,1,0,0,4,4,6],
  #[10,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 11 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,8],
  #[15,0,1,1,0,0,4,4,6],
  #[11,0,1,2,0,0,4,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[4,0,1,4,0,0,4,3,4],
  #[17,1,1,0,0,0,3,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[9,1,1,2,0,0,4,4,6],
  #[5,1,1,3,0,0,4,4,6],
  #[2,1,1,4,0,0,4,3,4],
  #[16,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 11 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w31 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,6,12],
  #[13,0,0,1,0,1,6,4,6],
  #[5,1,0,4,0,0,4,4,6],
  #[1,2,1,4,0,0,4,3,4],
  #[20,0,1,0,0,0,3,4,6],
  #[17,1,0,1,0,0,4,4,6],
  #[12,2,1,1,0,0,4,4,6],
  #[12,0,1,2,0,0,4,4,6],
  #[9,1,0,3,0,0,4,4,6],
  #[4,2,1,3,0,0,4,4,6],
  #[6,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 11 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,3,6],
  #[21,0,1,0,0,0,3,3,4],
  #[17,2,1,0,0,0,3,4,6],
  #[18,1,0,1,0,0,4,4,6],
  #[17,0,1,1,0,0,4,4,6],
  #[13,2,1,1,0,0,4,4,6],
  #[14,1,0,2,0,0,4,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[9,2,1,2,0,0,4,4,6],
  #[10,1,0,3,0,0,4,4,6],
  #[11,0,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 11 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,12],
  #[16,0,1,0,0,1,6,4,6],
  #[11,1,0,3,0,0,4,4,6],
  #[9,2,0,3,0,0,4,4,6],
  #[10,0,1,3,0,0,4,4,6],
  #[8,1,1,3,0,0,4,4,6],
  #[6,2,1,3,0,0,4,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[7,1,0,4,0,0,4,4,6],
  #[5,2,0,4,0,0,4,4,6],
  #[7,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 11 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,6,12],
  #[10,2,0,0,0,2,6,4,6],
  #[4,1,0,5,0,0,4,4,6],
  #[6,0,0,5,0,0,4,4,6],
  #[3,2,1,4,0,0,4,4,6],
  #[5,1,1,4,0,0,4,4,6],
  #[7,0,1,4,0,0,4,4,6],
  #[6,2,0,4,0,0,4,4,6],
  #[8,1,0,4,0,0,4,4,6],
  #[10,0,0,4,0,0,4,4,6],
  #[8,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 11 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,10],
  #[19,0,1,0,1,0,5,4,6],
  #[18,1,1,1,0,0,4,4,6],
  #[21,1,0,1,0,0,4,3,4],
  #[22,1,1,0,0,0,3,2,2],
  #[24,1,0,0,0,0,2,4,6],
  #[3,2,0,5,0,0,4,4,6],
  #[4,2,1,4,0,0,4,4,6],
  #[7,2,0,4,0,0,4,4,6],
  #[8,2,1,3,0,0,4,4,6],
  #[12,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 11 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,12],
  #[14,0,1,0,1,1,6,4,6],
  #[9,2,1,3,0,0,4,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[18,1,0,2,0,0,4,4,6],
  #[20,2,0,1,0,0,4,3,4],
  #[24,0,1,0,0,0,3,4,6],
  #[5,0,1,5,0,0,4,4,6],
  #[7,1,1,4,0,0,4,4,6],
  #[9,2,1,3,0,0,4,4,6],
  #[17,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 11 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,4,8],
  #[21,2,0,1,0,0,4,2,2],
  #[26,1,0,0,0,0,2,4,6],
  #[9,0,0,5,0,0,4,4,6],
  #[10,2,1,3,0,0,4,4,6],
  #[16,1,1,2,0,0,4,4,6],
  #[22,0,1,1,0,0,4,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[7,1,0,5,0,0,4,4,6],
  #[13,0,0,4,0,0,4,4,6],
  #[15,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 11 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,12],
  #[17,0,1,1,0,1,6,4,6],
  #[19,0,1,2,0,0,4,4,6],
  #[25,0,0,1,0,0,4,4,6],
  #[5,1,1,5,0,0,4,4,6],
  #[12,1,0,4,0,0,4,4,6],
  #[17,1,1,2,0,0,4,4,6],
  #[23,1,0,1,0,0,4,4,6],
  #[3,2,1,5,0,0,4,4,6],
  #[10,2,0,4,0,0,4,4,6],
  #[16,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 11 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,3,6],
  #[27,0,1,0,0,0,3,4,6],
  #[11,0,0,5,0,0,4,4,6],
  #[17,1,0,3,0,0,4,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[15,0,0,4,0,0,4,4,6],
  #[21,1,0,2,0,0,4,2,2],
  #[26,2,0,0,0,0,2,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[20,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 11 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,5,10],
  #[22,0,0,0,2,0,5,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[16,2,0,3,0,0,4,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[16,2,0,3,0,0,4,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[17,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 11 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[14,0,1,0,2,1,6,4,6],
  #[14,2,1,3,0,0,4,4,6],
  #[24,2,0,1,0,0,4,4,6],
  #[10,0,1,5,0,0,4,4,6],
  #[21,0,0,3,0,0,4,3,4],
  #[29,0,1,0,0,0,3,4,6],
  #[12,1,1,4,0,0,4,4,6],
  #[22,1,0,2,0,0,4,4,6],
  #[5,2,0,6,0,0,4,4,6],
  #[15,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 11 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[25,1,0,0,0,1,6,4,6],
  #[5,1,1,6,0,0,4,4,6],
  #[15,2,1,3,0,0,4,4,6],
  #[29,0,0,1,0,0,4,4,6],
  #[14,0,0,5,0,0,4,4,6],
  #[23,1,0,2,0,0,4,4,6],
  #[8,1,0,6,0,0,4,4,6],
  #[18,2,0,3,0,0,4,3,4],
  #[30,0,1,0,0,0,3,4,6],
  #[16,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 11 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w43 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[19,0,0,0,2,1,6,4,6],
  #[21,1,1,2,0,0,4,4,6],
  #[8,0,1,6,0,0,4,4,6],
  #[19,2,0,3,0,0,4,2,2],
  #[32,1,0,0,0,0,2,4,6],
  #[19,0,0,4,0,0,4,3,4],
  #[27,2,1,0,0,0,3,4,6],
  #[14,1,1,4,0,0,4,4,6],
  #[27,0,1,1,0,0,4,4,6],
  #[12,2,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 11 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w44 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,4,8],
  #[27,0,0,2,0,0,4,4,6],
  #[11,1,1,5,0,0,4,4,6],
  #[25,1,0,2,0,0,4,4,6],
  #[9,2,1,5,0,0,4,4,6],
  #[23,2,0,2,0,0,4,4,6],
  #[12,0,0,6,0,0,4,4,6],
  #[24,0,1,2,0,0,4,4,6],
  #[10,1,0,6,0,0,4,4,6],
  #[22,1,1,2,0,0,4,4,6],
  #[9,2,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 11 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,12],
  #[21,2,0,0,0,2,6,4,6],
  #[29,0,1,1,0,0,4,4,6],
  #[17,0,0,5,0,0,4,4,6],
  #[30,1,0,1,0,0,4,4,6],
  #[16,1,1,4,0,0,4,3,4],
  #[29,2,1,0,0,0,3,4,6],
  #[17,2,0,4,0,0,4,3,4],
  #[33,0,1,0,0,0,3,4,6],
  #[21,0,0,4,0,0,4,2,2],
  #[35,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 11 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w46 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,8],
  #[29,2,0,1,0,0,4,4,6],
  #[17,1,1,4,0,0,4,3,4],
  #[34,0,1,0,0,0,3,4,6],
  #[18,2,1,3,0,0,4,4,6],
  #[8,1,0,7,0,0,4,4,6],
  #[25,0,0,3,0,0,4,4,6],
  #[10,2,0,6,0,0,4,5,8],
  #[29,0,1,0,1,0,5,4,6],
  #[15,0,1,5,0,0,4,4,6],
  #[30,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 11 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w47 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,12],
  #[23,1,1,0,1,1,6,2,2],
  #[34,2,0,0,0,0,2,4,6],
  #[23,0,1,3,0,0,4,4,6],
  #[10,1,1,6,0,0,4,5,8],
  #[30,0,1,0,1,0,5,4,6],
  #[15,2,0,5,0,0,4,3,4],
  #[31,2,1,0,0,0,3,4,6],
  #[22,0,0,4,0,0,4,4,6],
  #[9,1,0,7,0,0,4,5,8],
  #[30,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 11 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w48 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,3,6],
  #[34,1,1,0,0,0,3,4,6],
  #[22,1,1,3,0,0,4,4,6],
  #[11,1,1,6,0,0,4,5,8],
  #[32,1,0,0,1,0,5,4,6],
  #[16,2,1,4,0,0,4,4,6],
  #[5,2,1,7,0,0,4,4,6],
  #[27,0,0,3,0,0,4,4,6],
  #[16,0,0,6,0,0,4,4,6],
  #[33,1,0,1,0,0,4,4,6],
  #[22,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 11 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w51 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[32,0,0,1,0,1,6,4,6],
  #[15,2,1,5,0,0,4,4,6],
  #[9,1,0,8,0,0,4,5,8],
  #[34,0,1,0,1,0,5,4,6],
  #[23,0,1,4,0,0,4,4,6],
  #[12,2,1,6,0,0,4,3,4],
  #[35,2,1,0,0,0,3,5,8],
  #[30,0,1,1,1,0,5,4,6],
  #[19,0,1,5,0,0,4,4,6],
  #[9,2,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 11 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w52 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[26,0,0,0,0,3,6,4,6],
  #[37,1,0,1,0,0,4,5,8],
  #[33,0,0,0,2,0,5,4,6],
  #[20,0,1,5,0,0,4,4,6],
  #[11,1,1,7,0,0,4,4,6],
  #[35,2,0,1,0,0,4,5,8],
  #[31,1,0,0,2,0,5,4,6],
  #[18,1,1,5,0,0,4,4,6],
  #[9,2,1,7,0,0,4,4,6],
  #[37,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 11 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[35,0,1,0,0,1,6,5,8],
  #[29,0,0,0,3,0,5,4,6],
  #[17,0,0,7,0,0,4,2,2],
  #[40,2,0,0,0,0,2,5,8],
  #[34,1,1,0,1,0,5,5,8],
  #[30,0,0,1,2,0,5,4,6],
  #[16,2,0,6,0,0,4,4,6],
  #[9,2,0,8,0,0,4,5,8],
  #[39,0,0,0,1,0,5,5,8],
  #[32,0,0,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 11 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w54 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[26,0,1,0,1,2,6,2,2],
  #[43,1,0,0,0,0,2,4,6],
  #[37,0,0,2,0,0,4,5,8],
  #[32,0,1,0,2,0,5,4,6],
  #[20,1,1,5,0,0,4,4,6],
  #[15,0,1,7,0,0,4,3,4],
  #[42,0,1,0,0,0,3,5,8],
  #[35,1,1,0,1,0,5,5,8],
  #[29,0,1,2,1,0,5,5,8],
  #[27,0,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 11 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w57 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,5,10],
  #[41,1,0,0,1,0,5,4,6],
  #[36,0,0,3,0,0,4,5,8],
  #[32,0,1,2,1,0,5,5,8],
  #[30,0,0,2,2,0,5,5,8],
  #[26,0,1,1,3,0,5,5,8],
  #[24,0,0,1,4,0,5,4,6],
  #[10,2,1,8,0,0,4,3,4],
  #[43,1,1,0,0,0,3,5,8],
  #[41,1,0,0,1,0,5,4,6],
  #[37,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 11 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w58 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[30,0,1,0,2,1,6,5,8],
  #[24,1,1,0,4,0,5,5,8],
  #[24,0,0,0,5,0,5,4,6],
  #[10,2,0,9,0,0,4,3,4],
  #[42,2,1,0,0,0,3,5,8],
  #[42,1,0,0,1,0,5,5,8],
  #[38,1,0,1,1,0,5,5,8],
  #[36,0,1,0,2,0,5,5,8],
  #[32,0,1,1,2,0,5,5,8],
  #[29,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 11 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w59 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,4,8],
  #[42,2,0,1,0,0,4,5,8],
  #[42,0,1,0,1,0,5,4,6],
  #[38,0,0,3,0,0,4,5,8],
  #[37,0,1,0,2,0,5,5,8],
  #[33,0,0,3,1,0,5,5,8],
  #[32,0,1,0,3,0,5,5,8],
  #[28,0,0,3,2,0,5,5,8],
  #[27,0,1,0,4,0,5,5,8],
  #[23,0,0,3,3,0,5,5,8],
  #[23,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 11 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w62 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,6,12],
  #[37,2,0,0,0,2,6,5,8],
  #[35,0,1,0,3,0,5,5,8],
  #[33,1,1,0,3,0,5,5,8],
  #[32,0,1,2,2,0,5,5,8],
  #[34,0,0,1,3,0,5,5,8],
  #[32,1,0,1,3,0,5,5,8],
  #[31,0,0,3,2,0,5,5,8],
  #[31,0,1,1,3,0,5,5,8],
  #[33,0,0,0,4,0,5,5,8],
  #[32,1,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 11 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w63 : Array (Array ℕ) := #[#[81,0,0,0,0,0,1,1,2],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 11 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w66 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,6,12],
  #[43,0,0,2,0,1,6,5,8],
  #[44,0,1,0,2,0,5,5,8],
  #[45,0,1,1,1,0,5,4,6],
  #[46,0,1,2,0,0,4,5,8],
  #[50,1,0,0,1,0,5,4,6],
  #[51,1,0,1,0,0,4,3,4],
  #[53,0,1,0,0,0,3,5,8],
  #[22,1,1,0,6,0,5,5,8],
  #[27,0,0,0,6,0,5,5,8],
  #[29,0,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 11 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w69 : Array (Array ℕ) := #[#[89,0,0,0,0,0,1,6,12],
  #[35,1,0,0,1,3,6,5,8],
  #[33,0,0,3,3,0,5,5,8],
  #[40,0,0,0,4,0,5,5,8],
  #[42,0,0,2,2,0,5,5,8],
  #[45,1,1,0,2,0,5,5,8],
  #[51,0,0,1,1,0,5,4,6],
  #[52,2,0,1,0,0,4,1,1],
  #[59,0,0,0,0,0,1,5,8],
  #[30,0,0,0,6,0,5,5,8],
  #[33,0,0,2,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 11 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w70 : Array (Array ℕ) := #[#[91,0,0,0,0,0,1,6,12],
  #[51,0,0,1,0,1,6,4,6],
  #[53,0,0,2,0,0,4,3,4],
  #[57,0,1,0,0,0,3,5,8],
  #[28,0,1,0,6,0,5,5,8],
  #[31,1,1,0,5,0,5,5,8],
  #[35,0,1,2,3,0,5,5,8],
  #[42,0,0,1,3,0,5,5,8],
  #[45,1,0,1,2,0,5,4,6],
  #[49,0,0,3,0,0,4,4,6],
  #[54,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 11 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w73 : Array (Array ℕ) := #[#[95,0,0,0,0,0,1,6,12],
  #[39,0,1,0,2,2,6,5,8],
  #[44,0,0,0,4,0,5,5,8],
  #[48,1,0,1,2,0,5,5,8],
  #[54,1,1,0,1,0,5,2,2],
  #[61,1,0,0,0,0,2,5,8],
  #[34,0,0,0,6,0,5,5,8],
  #[38,1,0,1,4,0,5,5,8],
  #[44,1,1,0,3,0,5,5,8],
  #[52,1,0,0,2,0,5,4,6],
  #[56,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_73 : Valid 11 73 (by decide) w73 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w76 : Array (Array ℕ) := #[#[100,0,0,0,0,0,1,4,8],
  #[58,0,0,2,0,0,4,5,8],
  #[32,0,0,0,7,0,5,5,8],
  #[39,0,1,0,5,0,5,5,8],
  #[48,0,0,1,3,0,5,5,8],
  #[55,0,1,1,1,0,5,2,2],
  #[62,2,0,0,0,0,2,5,8],
  #[37,0,0,0,6,0,5,5,8],
  #[44,0,1,0,4,0,5,5,8],
  #[53,0,0,1,2,0,5,4,6],
  #[60,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_76 : Valid 11 76 (by decide) w76 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w79 : Array (Array ℕ) := #[#[104,0,0,0,0,0,1,6,12],
  #[48,2,0,0,0,3,6,5,8],
  #[56,0,0,1,2,0,5,3,4],
  #[62,2,1,0,0,0,3,5,8],
  #[37,0,0,2,5,0,5,5,8],
  #[48,1,0,0,4,0,5,5,8],
  #[59,0,0,0,2,0,5,5,8],
  #[29,1,0,1,7,0,5,5,8],
  #[41,0,0,1,5,0,5,5,8],
  #[49,0,1,2,2,0,5,5,8],
  #[60,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_79 : Valid 11 79 (by decide) w79 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w82 : Array (Array ℕ) := #[#[109,0,0,0,0,0,1,3,6],
  #[69,0,1,0,0,0,3,5,8],
  #[41,0,1,1,5,0,5,5,8],
  #[53,1,1,0,3,0,5,4,6],
  #[65,0,1,1,0,0,4,5,8],
  #[37,0,1,2,5,0,5,5,8],
  #[53,0,0,0,4,0,5,4,6],
  #[61,0,1,2,0,0,4,5,8],
  #[36,1,0,0,7,0,5,5,8],
  #[49,0,0,1,4,0,5,5,8],
  #[61,1,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 11 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w87 : Array (Array ℕ) := #[#[116,0,0,0,0,0,1,6,12],
  #[59,0,1,0,2,1,6,4,6],
  #[73,0,0,1,0,0,4,5,8],
  #[48,0,0,0,6,0,5,5,8],
  #[60,0,0,3,1,0,5,5,8],
  #[35,0,0,2,7,0,5,5,8],
  #[53,0,0,0,5,0,5,4,6],
  #[65,0,0,3,0,0,4,5,8],
  #[40,0,0,2,6,0,5,5,8],
  #[58,0,0,0,4,0,5,4,6],
  #[70,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_87 : Valid 11 87 (by decide) w87 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w90 : Array (Array ℕ) := #[#[120,0,0,0,0,0,1,6,12],
  #[47,0,0,0,2,4,6,5,8],
  #[56,1,1,0,4,0,5,4,6],
  #[72,2,0,1,0,0,4,5,8],
  #[49,1,0,0,6,0,5,5,8],
  #[64,0,1,2,1,0,5,5,8],
  #[39,0,0,3,6,0,5,5,8],
  #[58,0,0,2,3,0,5,4,6],
  #[76,0,0,1,0,0,4,5,8],
  #[49,0,1,1,5,0,5,5,8],
  #[68,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_90 : Valid 11 90 (by decide) w90 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w93 : Array (Array ℕ) := #[#[125,0,0,0,0,0,1,6,12],
  #[67,2,0,0,0,2,6,5,8],
  #[39,1,1,0,8,0,5,5,8],
  #[59,1,1,0,4,0,5,3,4],
  #[78,1,1,0,0,0,3,5,8],
  #[55,0,0,1,5,0,5,5,8],
  #[74,0,0,1,1,0,5,5,8],
  #[47,0,0,3,5,0,5,5,8],
  #[66,0,0,3,1,0,5,5,8],
  #[44,0,0,0,8,0,5,5,8],
  #[64,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_93 : Valid 11 93 (by decide) w93 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w98 : Array (Array ℕ) := #[#[132,0,0,0,0,0,1,6,12],
  #[59,0,0,0,0,5,6,5,8],
  #[71,0,0,3,1,0,5,5,8],
  #[47,0,0,3,6,0,5,5,8],
  #[71,1,0,0,3,0,5,5,8],
  #[47,1,0,0,8,0,5,5,8],
  #[68,1,1,0,3,0,5,5,8],
  #[44,1,1,0,8,0,5,5,8],
  #[67,1,0,1,3,0,5,5,8],
  #[43,1,0,1,8,0,5,5,8],
  #[69,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_98 : Valid 11 98 (by decide) w98 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w103 : Array (Array ℕ) := #[#[140,0,0,0,0,0,1,6,12],
  #[83,0,0,1,0,1,6,5,8],
  #[57,0,1,1,6,0,5,4,6],
  #[82,0,1,2,0,0,4,5,8],
  #[61,0,1,0,6,0,5,4,6],
  #[86,0,1,1,0,0,4,5,8],
  #[63,1,0,1,5,0,5,3,4],
  #[90,0,1,0,0,0,3,5,8],
  #[66,1,0,0,5,0,5,5,8],
  #[42,0,1,1,9,0,5,5,8],
  #[68,0,1,2,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_103 : Valid 11 103 (by decide) w103 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w108 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,6,12],
  #[68,0,1,1,0,4,6,4,6],
  #[90,2,0,1,0,0,4,5,8],
  #[68,1,1,0,5,0,5,5,8],
  #[49,0,0,0,10,0,5,5,8],
  #[76,0,1,1,3,0,5,5,8],
  #[53,0,1,2,7,0,5,5,8],
  #[83,1,1,0,2,0,5,5,8],
  #[64,0,0,0,7,0,5,4,6],
  #[91,0,1,1,0,0,4,5,8],
  #[68,0,1,2,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_108 : Valid 11 108 (by decide) w108 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w115 : Array (Array ℕ) := #[#[158,0,0,0,0,0,1,4,8],
  #[97,2,0,1,0,0,4,5,8],
  #[78,1,0,0,5,0,5,5,8],
  #[56,1,1,0,9,0,5,5,8],
  #[92,0,1,0,2,0,5,5,8],
  #[71,0,0,1,6,0,5,5,8],
  #[49,0,1,1,10,0,5,5,8],
  #[83,0,0,3,2,0,5,5,8],
  #[64,1,0,0,8,0,5,5,8],
  #[100,0,0,0,1,0,5,5,8],
  #[78,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_115 : Valid 11 115 (by decide) w115 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w120 : Array (Array ℕ) := #[#[165,0,0,0,0,0,1,6,12],
  #[82,2,0,0,0,4,6,5,8],
  #[58,0,1,0,10,0,5,5,8],
  #[94,0,1,2,1,0,5,5,8],
  #[76,0,0,1,6,0,5,5,8],
  #[55,1,0,1,10,0,5,5,8],
  #[93,0,1,1,2,0,5,5,8],
  #[75,0,0,0,7,0,5,5,8],
  #[54,1,0,0,11,0,5,5,8],
  #[92,0,1,0,3,0,5,5,8],
  #[71,1,1,0,7,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 11 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w127 : Array (Array ℕ) := #[#[175,0,0,0,0,0,1,6,12],
  #[70,0,0,0,0,8,6,5,8],
  #[99,0,0,2,2,0,5,5,8],
  #[82,0,0,0,7,0,5,5,8],
  #[61,0,0,3,9,0,5,5,8],
  #[107,0,0,0,2,0,5,5,8],
  #[85,0,0,3,4,0,5,5,8],
  #[69,0,0,1,9,0,5,4,6],
  #[109,2,0,1,0,0,4,5,8],
  #[93,0,0,1,4,0,5,5,8],
  #[73,1,1,0,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_127 : Valid 11 127 (by decide) w127 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w136 : Array (Array ℕ) := #[#[189,0,0,0,0,0,1,6,12],
  #[104,0,0,1,0,3,6,5,8],
  #[80,0,1,2,7,0,5,5,8],
  #[65,0,1,1,11,0,5,4,6],
  #[114,0,0,3,0,0,4,5,8],
  #[98,0,0,2,4,0,5,5,8],
  #[82,0,0,1,8,0,5,5,8],
  #[67,0,0,0,12,0,5,5,8],
  #[114,0,1,1,1,0,5,5,8],
  #[98,0,1,0,5,0,5,5,8],
  #[81,1,0,1,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_136 : Valid 11 136 (by decide) w136 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w145 : Array (Array ℕ) := #[#[202,0,0,0,0,0,1,6,12],
  #[86,0,0,2,0,7,6,3,4],
  #[132,0,1,0,0,0,3,5,8],
  #[117,0,1,0,3,0,5,5,8],
  #[102,0,1,0,6,0,5,5,8],
  #[87,0,1,0,9,0,5,5,8],
  #[73,0,1,0,12,0,5,4,6],
  #[128,0,1,1,0,0,4,5,8],
  #[113,0,1,1,3,0,5,5,8],
  #[98,0,1,1,6,0,5,5,8],
  #[84,0,1,1,9,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_145 : Valid 11 145 (by decide) w145 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w154 : Array (Array ℕ) := #[#[216,0,0,0,0,0,1,6,12],
  #[125,0,1,1,0,2,6,5,8],
  #[108,0,1,2,5,0,5,5,8],
  #[97,1,0,0,9,0,5,5,8],
  #[83,1,0,1,11,0,5,5,8],
  #[72,0,1,0,14,0,5,5,8],
  #[135,0,0,1,1,0,5,5,8],
  #[121,0,0,2,3,0,5,5,8],
  #[107,0,0,3,5,0,5,5,8],
  #[94,1,1,0,9,0,5,5,8],
  #[85,0,0,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_154 : Valid 11 154 (by decide) w154 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w165 : Array (Array ℕ) := #[#[232,0,0,0,0,0,1,6,12],
  #[106,0,1,1,0,7,6,5,8],
  #[84,0,1,2,12,0,5,5,8],
  #[77,0,0,1,15,0,5,5,8],
  #[147,0,1,0,1,0,5,5,8],
  #[135,1,1,0,3,0,5,5,8],
  #[124,0,1,2,4,0,5,5,8],
  #[116,0,0,1,7,0,5,5,8],
  #[104,1,0,1,9,0,5,5,8],
  #[93,0,0,3,10,0,5,5,8],
  #[84,0,1,1,13,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_165 : Valid 11 165 (by decide) w165 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w178 : Array (Array ℕ) := #[#[252,0,0,0,0,0,1,5,10],
  #[155,0,1,0,2,0,5,5,8],
  #[146,0,0,3,2,0,5,5,8],
  #[140,0,1,0,5,0,5,5,8],
  #[131,0,0,3,5,0,5,5,8],
  #[125,0,1,0,8,0,5,5,8],
  #[116,0,0,3,8,0,5,5,8],
  #[110,0,1,0,11,0,5,5,8],
  #[101,0,0,3,11,0,5,5,8],
  #[95,0,1,0,14,0,5,5,8],
  #[87,0,0,3,14,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_178 : Valid 11 178 (by decide) w178 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w193 : Array (Array ℕ) := #[#[274,0,0,0,0,0,1,6,12],
  #[138,0,1,0,0,7,6,5,8],
  #[124,0,0,1,11,0,5,5,8],
  #[118,1,1,0,12,0,5,5,8],
  #[115,0,0,2,12,0,5,5,8],
  #[113,0,0,0,14,0,5,5,8],
  #[106,0,0,3,13,0,5,5,8],
  #[104,0,0,1,15,0,5,5,8],
  #[98,1,1,0,16,0,5,5,8],
  #[95,0,0,2,16,0,5,5,8],
  #[94,0,0,0,18,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_193 : Valid 11 193 (by decide) w193 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w210 : Array (Array ℕ) := #[#[300,0,0,0,0,0,1,1,2],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_210 : Valid 11 210 (by decide) w210 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w231 : Array (Array ℕ) := #[#[331,0,0,0,0,0,1,6,12],
  #[180,0,0,0,1,6,6,5,8],
  #[176,0,0,0,9,0,5,5,8],
  #[181,0,0,0,8,0,5,5,8],
  #[186,0,0,0,7,0,5,5,8],
  #[191,0,0,0,6,0,5,5,8],
  #[196,0,0,0,5,0,5,5,8],
  #[201,0,0,0,4,0,5,5,8],
  #[206,0,0,0,3,0,5,5,8],
  #[211,0,0,0,2,0,5,5,8],
  #[216,0,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_231 : Valid 11 231 (by decide) w231 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w258 : Array (Array ℕ) := #[#[371,0,0,0,0,0,1,6,12],
  #[156,0,1,0,1,14,6,5,8],
  #[148,0,0,0,20,0,5,5,8],
  #[157,1,0,1,17,0,5,5,8],
  #[168,1,1,0,15,0,5,5,8],
  #[181,1,0,0,13,0,5,5,8],
  #[191,0,0,3,9,0,5,5,8],
  #[202,0,1,2,7,0,5,5,8],
  #[215,0,0,2,5,0,5,5,8],
  #[226,0,1,1,3,0,5,5,8],
  #[239,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_258 : Valid 11 258 (by decide) w258 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w289 : Array (Array ℕ) := #[#[418,0,0,0,0,0,1,6,12],
  #[241,0,0,2,0,5,6,5,8],
  #[252,0,1,1,4,0,5,5,8],
  #[271,1,0,0,1,0,5,5,8],
  #[147,1,0,0,26,0,5,5,8],
  #[166,0,1,0,22,0,5,5,8],
  #[183,0,1,2,17,0,5,5,8],
  #[203,1,0,1,14,0,5,5,8],
  #[222,0,1,1,10,0,5,5,8],
  #[242,1,0,0,7,0,5,5,8],
  #[261,0,1,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_289 : Valid 11 289 (by decide) w289 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w328 : Array (Array ℕ) := #[#[476,0,0,0,0,0,1,6,12],
  #[218,2,0,0,0,16,6,5,8],
  #[222,0,1,2,17,0,5,5,8],
  #[251,0,0,3,11,0,5,6,10],
  #[287,1,0,0,1,4,6,5,8],
  #[307,1,1,0,1,0,5,5,8],
  #[173,1,1,0,28,0,5,5,8],
  #[202,1,0,1,22,0,5,5,8],
  #[233,0,0,0,17,0,5,5,8],
  #[260,0,1,0,11,0,5,6,10],
  #[293,1,0,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_328 : Valid 11 328 (by decide) w328 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w381 : Array (Array ℕ) := #[#[556,0,0,0,0,0,1,6,12],
  #[342,0,0,1,0,4,6,5,8],
  #[188,0,1,0,36,0,5,5,8],
  #[231,0,0,0,28,0,5,5,8],
  #[270,1,0,1,19,0,5,6,10],
  #[322,0,1,1,0,7,6,6,10],
  #[356,1,0,0,0,2,6,5,8],
  #[204,0,0,3,31,0,5,5,8],
  #[245,0,1,2,23,0,5,5,8],
  #[288,0,0,2,15,0,5,6,10],
  #[336,1,1,0,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_381 : Valid 11 381 (by decide) w381 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w452 : Array (Array ℕ) := #[#[662,0,0,0,0,0,1,6,12],
  #[329,1,1,0,0,18,6,6,10],
  #[378,0,0,1,0,10,6,6,10],
  #[422,0,1,0,2,1,6,5,8],
  #[255,1,0,0,37,0,5,5,8],
  #[314,0,1,0,25,0,5,6,10],
  #[388,0,0,0,0,9,6,6,10],
  #[431,2,0,0,0,1,6,5,8],
  #[267,0,0,0,35,0,5,5,8],
  #[324,0,0,2,22,0,5,6,10],
  #[393,0,1,1,0,7,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_452 : Valid 11 452 (by decide) w452 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w553 : Array (Array ℕ) := #[#[814,0,0,0,0,0,1,6,12],
  #[529,0,1,1,0,1,6,5,8],
  #[336,0,0,3,39,0,5,6,10],
  #[447,0,0,0,0,16,6,6,10],
  #[510,0,0,2,0,4,6,5,8],
  #[314,0,0,1,45,0,5,6,10],
  #[426,0,1,0,0,19,6,6,10],
  #[494,0,0,0,0,8,6,5,8],
  #[288,1,1,0,50,0,5,6,10],
  #[407,0,0,1,0,22,6,6,10],
  #[474,0,1,0,0,11,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_553 : Valid 11 553 (by decide) w553 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w714 : Array (Array ℕ) := #[#[1055,0,0,0,0,0,1,6,12],
  #[565,1,0,0,1,22,6,6,10],
  #[664,0,1,0,0,6,6,5,8],
  #[422,0,0,3,54,0,5,6,10],
  #[579,0,0,0,1,20,6,6,10],
  #[675,2,0,0,0,4,6,6,10],
  #[490,2,0,0,0,35,6,6,10],
  #[589,0,1,1,0,18,6,6,10],
  #[689,1,0,0,0,2,6,6,10],
  #[504,1,0,0,0,33,6,6,10],
  #[601,0,1,0,2,15,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_714 : Valid 11 714 (by decide) w714 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1005 : Array (Array ℕ) := #[#[1491,0,0,0,0,0,1,6,12],
  #[625,2,0,0,0,61,6,6,10],
  #[781,1,1,0,1,34,6,6,10],
  #[939,1,0,0,1,8,6,6,10],
  #[695,1,0,1,0,49,6,6,10],
  #[851,1,1,0,0,23,6,5,8],
  #[515,0,0,0,96,0,5,6,10],
  #[765,0,0,2,0,37,6,6,10],
  #[921,0,1,1,0,11,6,6,10],
  #[679,0,0,0,2,51,6,6,10],
  #[835,2,0,0,0,26,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1005 : Valid 11 1005 (by decide) w1005 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1680 : Array (Array ℕ) := #[#[2504,0,0,0,0,0,1,6,12],
  #[1431,1,1,0,1,38,6,6,10],
  #[1055,0,1,0,0,102,6,6,10],
  #[1345,0,1,0,2,52,6,6,10],
  #[1637,0,1,0,1,4,6,6,10],
  #[1258,2,0,0,0,68,6,6,10],
  #[1549,1,0,1,0,19,6,6,10],
  #[1171,1,0,0,1,82,6,6,10],
  #[1463,1,0,0,0,34,6,6,10],
  #[1084,0,0,0,2,96,6,6,10],
  #[1377,0,0,0,1,48,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1680 : Valid 11 1680 (by decide) w1680 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w5061 : Array (Array ℕ) := #[#[7575,0,0,0,0,0,1,6,12],
  #[3467,0,0,0,0,264,6,6,10],
  #[4433,0,0,0,1,102,6,6,10],
  #[3378,0,0,0,1,278,6,6,10],
  #[4344,0,0,0,2,116,6,6,10],
  #[3289,0,0,0,2,292,6,6,10],
  #[4258,0,0,0,0,132,6,6,10],
  #[3203,0,0,0,0,308,6,6,10],
  #[4169,0,0,0,1,146,6,6,10],
  #[3114,0,0,0,1,322,6,6,10],
  #[4081,0,0,0,2,160,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_5061 : Valid 11 5061 (by decide) w5061 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_25

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

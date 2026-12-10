import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w29 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,6,12],
  #[9,1,1,0,0,1,6,5,8],
  #[12,0,1,0,1,0,5,4,6],
  #[14,1,0,1,0,0,4,2,2],
  #[17,1,0,0,0,0,2,4,6],
  #[1,2,1,3,0,0,4,5,8],
  #[9,1,0,1,1,0,5,5,8],
  #[13,1,0,0,1,0,5,3,4],
  #[12,2,1,0,0,0,3,4,6],
  #[1,0,1,4,0,0,4,4,6],
  #[5,0,1,3,0,0,4,4,6],
  #[9,0,1,2,0,0,4,4,6],
  #[13,0,1,1,0,0,4,3,4],
  #[17,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 14 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,4],
  #[18,1,0,0,0,0,2,4,6],
  #[6,0,1,3,0,0,4,4,6],
  #[13,0,0,2,0,0,4,3,4],
  #[17,0,1,0,0,0,3,4,6],
  #[2,2,1,3,0,0,4,5,8],
  #[11,1,1,0,1,0,5,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,5,8],
  #[12,0,0,1,1,0,5,4,6],
  #[14,1,0,1,0,0,4,4,6],
  #[2,0,1,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[14,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 14 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w31 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,10],
  #[14,1,0,0,1,0,5,4,6],
  #[1,1,1,4,0,0,4,4,6],
  #[11,0,1,2,0,0,4,2,2],
  #[17,2,0,0,0,0,2,5,8],
  #[10,0,1,1,1,0,5,4,6],
  #[17,0,0,1,0,0,4,5,8],
  #[9,0,1,0,2,0,5,5,8],
  #[16,0,0,0,1,0,5,4,6],
  #[3,0,1,4,0,0,4,5,8],
  #[12,1,1,0,1,0,5,2,2],
  #[19,1,0,0,0,0,2,4,6],
  #[10,0,0,3,0,0,4,3,4],
  #[16,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 14 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,10],
  #[10,0,1,0,2,0,5,4,6],
  #[16,1,0,1,0,0,4,5,8],
  #[10,0,0,2,1,0,5,4,6],
  #[18,0,0,1,0,0,4,5,8],
  #[11,1,0,0,2,0,5,3,4],
  #[15,2,1,0,0,0,3,5,8],
  #[13,0,0,0,2,0,5,3,4],
  #[17,1,1,0,0,0,3,5,8],
  #[11,0,1,1,1,0,5,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[11,0,0,3,0,0,4,2,2],
  #[18,2,0,0,0,0,2,5,8],
  #[13,1,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 14 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,3,6],
  #[18,1,1,0,0,0,3,5,8],
  #[12,1,0,1,1,0,5,5,8],
  #[9,0,0,0,3,0,5,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[9,1,1,0,2,0,5,3,4],
  #[16,2,1,0,0,0,3,4,6],
  #[11,0,0,3,0,0,4,5,8],
  #[7,1,0,0,3,0,5,4,6],
  #[15,0,0,2,0,0,4,5,8],
  #[8,0,1,2,1,0,5,4,6],
  #[19,0,0,1,0,0,4,5,8],
  #[11,0,1,1,1,0,5,5,8],
  #[7,0,0,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 14 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,6,12],
  #[14,2,0,0,0,1,6,5,8],
  #[8,0,0,3,1,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[13,1,0,1,1,0,5,5,8],
  #[8,0,0,3,1,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[13,1,0,1,1,0,5,5,8],
  #[8,0,0,3,1,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[13,1,0,1,1,0,5,5,8],
  #[8,0,0,3,1,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[14,1,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 14 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,12],
  #[10,1,1,0,1,1,6,3,4],
  #[22,0,1,0,0,0,3,5,8],
  #[18,1,0,0,1,0,5,5,8],
  #[13,0,1,1,1,0,5,5,8],
  #[10,1,0,1,2,0,5,2,2],
  #[23,1,0,0,0,0,2,4,6],
  #[18,0,1,1,0,0,4,5,8],
  #[14,1,0,1,1,0,5,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[8,0,1,0,3,0,5,4,6],
  #[19,1,0,1,0,0,4,4,6],
  #[14,0,1,2,0,0,4,5,8],
  #[14,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 14 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,4,8],
  #[19,0,1,1,0,0,4,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[14,1,0,0,2,0,5,5,8],
  #[10,1,0,1,2,0,5,5,8],
  #[9,0,1,0,3,0,5,3,4],
  #[21,1,1,0,0,0,3,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[17,0,0,1,1,0,5,5,8],
  #[13,0,0,2,1,0,5,5,8],
  #[9,0,0,3,1,0,5,5,8],
  #[7,1,1,0,3,0,5,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[20,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 14 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,10],
  #[14,0,1,0,2,0,5,5,8],
  #[13,0,0,1,2,0,5,5,8],
  #[10,0,1,1,2,0,5,5,8],
  #[9,0,0,2,2,0,5,5,8],
  #[7,0,1,2,2,0,5,2,2],
  #[23,2,0,0,0,0,2,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[20,1,0,0,1,0,5,5,8],
  #[17,1,1,0,1,0,5,5,8],
  #[16,1,0,1,1,0,5,5,8],
  #[17,0,0,0,2,0,5,5,8],
  #[16,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 14 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,2,4],
  #[24,2,0,0,0,0,2,3,4],
  #[25,0,1,0,0,0,3,3,4],
  #[23,1,1,0,0,0,3,3,4],
  #[21,2,1,0,0,0,3,4,6],
  #[24,0,0,1,0,0,4,4,6],
  #[22,1,0,1,0,0,4,4,6],
  #[20,2,0,1,0,0,4,4,6],
  #[21,0,1,1,0,0,4,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[21,1,0,0,1,0,5,4,6],
  #[20,0,0,2,0,0,4,5,8],
  #[20,0,1,0,1,0,5,5,8],
  #[19,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 14 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,12],
  #[21,1,0,0,0,1,6,5,8],
  #[19,1,1,0,1,0,5,4,6],
  #[21,0,0,2,0,0,4,5,8],
  #[24,0,0,0,1,0,5,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[25,0,0,1,0,0,4,3,4],
  #[24,1,1,0,0,0,3,2,2],
  #[25,2,0,0,0,0,2,1,1],
  #[28,0,0,0,0,0,1,5,8],
  #[10,0,0,1,3,0,5,5,8],
  #[9,1,1,0,3,0,5,5,8],
  #[11,0,0,2,2,0,5,5,8],
  #[16,0,0,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 14 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,12],
  #[15,0,1,0,0,2,6,5,8],
  #[13,0,1,1,2,0,5,5,8],
  #[14,0,1,2,1,0,5,5,8],
  #[18,1,0,0,2,0,5,5,8],
  #[19,1,0,1,1,0,5,5,8],
  #[22,0,1,0,1,0,5,4,6],
  #[23,0,1,1,0,0,4,3,4],
  #[23,2,1,0,0,0,3,2,2],
  #[27,1,0,0,0,0,2,5,8],
  #[11,0,0,1,3,0,5,5,8],
  #[12,0,0,2,2,0,5,5,8],
  #[13,0,0,3,1,0,5,5,8],
  #[16,1,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 14 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,5,10],
  #[26,0,0,0,1,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[12,0,0,1,3,0,5,5,8],
  #[14,0,1,1,2,0,5,5,8],
  #[18,0,0,2,1,0,5,4,6],
  #[20,0,1,2,0,0,4,4,6],
  #[23,2,0,1,0,0,4,2,2],
  #[28,1,0,0,0,0,2,5,8],
  #[11,1,1,0,3,0,5,5,8],
  #[15,1,0,1,2,0,5,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[23,0,1,0,1,0,5,4,6],
  #[28,0,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 14 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,6,12],
  #[18,0,1,0,1,1,6,5,8],
  #[20,0,1,1,1,0,5,5,8],
  #[27,0,0,0,1,0,5,2,2],
  #[29,1,0,0,0,0,2,5,8],
  #[14,0,1,0,3,0,5,5,8],
  #[17,1,1,0,2,0,5,4,6],
  #[21,0,1,2,0,0,4,4,6],
  #[27,0,0,1,0,0,4,5,8],
  #[10,0,0,3,2,0,5,5,8],
  #[15,0,1,1,2,0,5,5,8],
  #[22,0,0,0,2,0,5,5,8],
  #[25,1,0,0,1,0,5,2,2],
  #[28,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 14 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w43 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,3,6],
  #[29,0,1,0,0,0,3,5,8],
  #[15,0,1,0,3,0,5,5,8],
  #[21,1,0,0,2,0,5,4,6],
  #[25,0,1,1,0,0,4,5,8],
  #[11,0,1,1,3,0,5,5,8],
  #[17,1,0,1,2,0,5,4,6],
  #[22,0,1,2,0,0,4,3,4],
  #[29,0,1,0,0,0,3,5,8],
  #[15,0,1,0,3,0,5,5,8],
  #[21,1,0,0,2,0,5,4,6],
  #[25,0,1,1,0,0,4,5,8],
  #[11,0,1,1,3,0,5,5,8],
  #[18,1,0,1,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 14 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w44 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[24,0,0,1,0,1,6,4,6],
  #[29,0,0,1,0,0,4,5,8],
  #[14,1,1,0,3,0,5,5,8],
  #[22,0,1,1,1,0,5,3,4],
  #[28,1,1,0,0,0,3,5,8],
  #[16,0,0,2,2,0,5,5,8],
  #[23,1,0,1,1,0,5,2,2],
  #[29,2,0,0,0,0,2,5,8],
  #[19,0,0,0,3,0,5,4,6],
  #[22,0,1,2,0,0,4,5,8],
  #[11,0,1,0,4,0,5,5,8],
  #[17,0,0,3,1,0,5,5,8],
  #[27,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 14 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[16,1,0,0,1,2,6,5,8],
  #[20,1,1,0,2,0,5,4,6],
  #[28,1,0,1,0,0,4,5,8],
  #[15,1,1,0,3,0,5,5,8],
  #[23,1,0,1,1,0,5,5,8],
  #[10,1,1,0,4,0,5,5,8],
  #[19,1,0,1,2,0,5,5,8],
  #[29,0,0,0,1,0,5,5,8],
  #[14,1,0,1,3,0,5,5,8],
  #[25,0,0,0,2,0,5,3,4],
  #[31,0,1,0,0,0,3,5,8],
  #[20,0,0,0,3,0,5,5,8],
  #[27,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 14 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w46 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,12],
  #[29,0,0,0,0,1,6,5,8],
  #[16,0,0,0,4,0,5,5,8],
  #[26,0,0,0,2,0,5,1,1],
  #[35,0,0,0,0,0,1,5,8],
  #[20,0,1,2,1,0,5,3,4],
  #[28,2,1,0,0,0,3,5,8],
  #[21,0,0,0,3,0,5,5,8],
  #[30,0,0,0,1,0,5,5,8],
  #[15,0,1,2,2,0,5,4,6],
  #[24,0,1,2,0,0,4,5,8],
  #[16,0,0,0,4,0,5,5,8],
  #[26,0,0,0,2,0,5,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 14 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w47 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,12],
  #[21,0,0,0,2,1,6,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[17,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 14 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w48 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,8],
  #[29,2,0,1,0,0,4,5,8],
  #[21,0,1,1,2,0,5,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[22,1,1,0,2,0,5,5,8],
  #[12,0,1,2,3,0,5,5,8],
  #[25,0,1,1,1,0,5,5,8],
  #[18,0,0,0,4,0,5,5,8],
  #[27,1,1,0,1,0,5,5,8],
  #[17,0,1,2,2,0,5,4,6],
  #[30,0,1,1,0,0,4,5,8],
  #[23,0,0,0,3,0,5,3,4],
  #[32,1,1,0,0,0,3,5,8],
  #[23,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 14 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w49 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,12],
  #[22,1,1,0,1,1,6,5,8],
  #[12,0,0,3,3,0,5,5,8],
  #[26,0,1,1,1,0,5,5,8],
  #[17,0,0,3,2,0,5,4,6],
  #[31,0,1,1,0,0,4,5,8],
  #[21,0,0,3,1,0,5,5,8],
  #[13,1,0,1,4,0,5,4,6],
  #[26,0,0,3,0,0,4,5,8],
  #[18,1,0,1,3,0,5,4,6],
  #[30,2,0,1,0,0,4,5,8],
  #[22,1,0,1,2,0,5,5,8],
  #[15,0,0,1,4,0,5,5,8],
  #[29,1,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 14 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w50 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,3,6],
  #[36,0,1,0,0,0,3,5,8],
  #[27,1,0,0,2,0,5,5,8],
  #[18,0,1,1,3,0,5,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[25,0,0,1,2,0,5,5,8],
  #[15,1,1,0,4,0,5,5,8],
  #[31,0,1,0,1,0,5,5,8],
  #[22,1,0,0,3,0,5,5,8],
  #[13,0,1,1,4,0,5,4,6],
  #[27,0,0,3,0,0,4,5,8],
  #[21,0,0,1,3,0,5,3,4],
  #[32,2,1,0,0,0,3,5,8],
  #[27,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 14 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w51 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[27,0,1,1,0,1,6,5,8],
  #[21,0,0,0,4,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[27,0,0,2,1,0,5,5,8],
  #[19,0,0,3,2,0,5,3,4],
  #[35,1,1,0,0,0,3,5,8],
  #[30,0,0,0,2,0,5,5,8],
  #[22,0,0,1,3,0,5,2,2],
  #[36,2,0,0,0,0,2,4,6],
  #[28,0,0,3,0,0,4,5,8],
  #[21,1,1,0,3,0,5,1,1],
  #[40,0,0,0,0,0,1,5,8],
  #[32,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 14 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w52 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,6,12],
  #[20,2,0,0,0,3,6,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[26,1,1,0,2,0,5,5,8],
  #[20,0,0,3,2,0,5,2,2],
  #[39,1,0,0,0,0,2,4,6],
  #[30,0,1,2,0,0,4,5,8],
  #[24,0,1,1,2,0,5,5,8],
  #[19,0,1,0,4,0,5,4,6],
  #[37,0,0,1,0,0,4,5,8],
  #[31,0,0,0,2,0,5,5,8],
  #[21,1,1,0,3,0,5,5,8],
  #[15,0,0,3,3,0,5,5,8],
  #[35,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 14 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[33,0,1,0,0,1,6,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[20,0,0,2,3,0,5,2,2],
  #[38,2,0,0,0,0,2,5,8],
  #[32,1,1,0,1,0,5,5,8],
  #[28,0,0,1,2,0,5,5,8],
  #[20,0,0,3,2,0,5,5,8],
  #[18,0,0,0,5,0,5,5,8],
  #[37,0,0,0,1,0,5,5,8],
  #[29,0,0,2,1,0,5,5,8],
  #[22,1,1,0,3,0,5,5,8],
  #[19,0,0,1,4,0,5,4,6],
  #[39,0,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 14 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w54 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[23,0,0,2,0,2,6,5,8],
  #[16,0,0,2,4,0,5,4,6],
  #[36,0,1,1,0,0,4,5,8],
  #[31,0,1,1,1,0,5,5,8],
  #[26,0,1,1,2,0,5,5,8],
  #[21,0,1,1,3,0,5,5,8],
  #[17,0,1,1,4,0,5,4,6],
  #[39,0,0,1,0,0,4,6,10],
  #[35,1,0,0,0,1,6,5,8],
  #[29,0,0,1,2,0,5,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[20,0,0,1,4,0,5,3,4],
  #[41,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 14 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w55 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,4,8],
  #[36,0,0,2,0,0,4,5,8],
  #[34,0,0,0,2,0,5,5,8],
  #[27,0,0,3,1,0,5,5,8],
  #[25,0,0,1,3,0,5,5,8],
  #[19,1,1,0,4,0,5,5,8],
  #[17,0,0,2,4,0,5,4,6],
  #[40,0,0,1,0,0,4,5,8],
  #[34,1,1,0,1,0,5,6,10],
  #[32,1,0,1,0,1,6,6,10],
  #[32,0,0,0,0,2,6,5,8],
  #[22,0,0,3,2,0,5,5,8],
  #[21,0,0,1,4,0,5,1,1],
  #[45,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 14 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[27,1,0,1,0,2,6,5,8],
  #[22,0,1,0,4,0,5,5,8],
  #[18,0,1,1,4,0,5,5,8],
  #[15,0,1,2,4,0,5,4,6],
  #[41,0,0,1,0,0,4,4,6],
  #[37,0,0,2,0,0,4,6,10],
  #[36,0,1,0,0,1,6,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[33,0,0,0,0,2,6,5,8],
  #[26,0,0,1,3,0,5,5,8],
  #[22,0,0,2,3,0,5,5,8],
  #[18,0,0,3,3,0,5,5,8],
  #[17,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 14 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w57 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,4,8],
  #[42,0,0,1,0,0,4,5,8],
  #[41,0,0,0,1,0,5,5,8],
  #[36,1,1,0,1,0,5,6,10],
  #[37,0,1,0,0,1,6,6,10],
  #[34,1,0,1,0,1,6,6,10],
  #[33,1,0,0,1,1,6,6,10],
  #[34,0,0,0,0,2,6,6,10],
  #[29,1,1,0,0,2,6,5,8],
  #[24,0,0,3,2,0,5,5,8],
  #[23,0,0,2,3,0,5,5,8],
  #[22,0,0,1,4,0,5,5,8],
  #[21,0,0,0,5,0,5,5,8],
  #[18,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 14 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_29

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

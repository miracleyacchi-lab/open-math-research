import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w25 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[2,0,5,0,0,0,3,3,4],
  #[0,2,5,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[13,2,0,0,0,0,2,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[5,6,0,0,0,0,2,2,2],
  #[1,8,0,0,0,0,2,3,4],
  #[6,1,3,0,0,0,3,3,4],
  #[5,0,4,0,0,0,3,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[1,1,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 12 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w26 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,1,2],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 12 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w27 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,10],
  #[14,0,0,0,1,0,5,4,6],
  #[11,2,0,1,0,0,4,4,6],
  #[15,0,0,1,0,0,4,3,4],
  #[14,1,1,0,0,0,3,2,2],
  #[15,2,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,4,6],
  #[3,0,0,4,0,0,4,4,6],
  #[2,1,1,3,0,0,4,4,6],
  #[3,2,0,3,0,0,4,4,6],
  #[7,0,0,3,0,0,4,4,6],
  #[7,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 12 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w28 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,5,10],
  #[10,0,0,0,2,0,5,4,6],
  #[9,0,1,2,0,0,4,4,6],
  #[11,1,1,1,0,0,4,3,4],
  #[12,2,1,0,0,0,3,4,6],
  #[1,0,1,4,0,0,4,4,6],
  #[3,1,1,3,0,0,4,4,6],
  #[5,2,1,2,0,0,4,4,6],
  #[12,0,0,2,0,0,4,4,6],
  #[14,1,0,1,0,0,4,2,2],
  #[15,2,0,0,0,0,2,4,6],
  #[6,0,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 12 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,6],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[10,2,1,1,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[10,2,1,1,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[10,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 12 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,10],
  #[12,1,1,0,1,0,5,3,4],
  #[16,1,1,0,0,0,3,4,6],
  #[3,2,1,3,0,0,4,4,6],
  #[12,1,0,2,0,0,4,3,4],
  #[18,0,1,0,0,0,3,4,6],
  #[5,1,1,3,0,0,4,4,6],
  #[14,0,0,2,0,0,4,2,2],
  #[17,2,0,0,0,0,2,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[11,2,1,1,0,0,4,2,2],
  #[21,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 12 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w31 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,6,12],
  #[9,0,0,2,0,1,6,4,6],
  #[12,0,1,2,0,0,4,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[8,0,1,3,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[4,0,1,4,0,0,4,4,6],
  #[12,0,1,2,0,0,4,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[8,0,1,3,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[5,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 12 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,8],
  #[16,0,1,1,0,0,4,4,6],
  #[6,1,0,4,0,0,4,4,6],
  #[14,1,1,1,0,0,4,4,6],
  #[4,2,0,4,0,0,4,4,6],
  #[12,2,1,1,0,0,4,4,6],
  #[5,0,1,4,0,0,4,4,6],
  #[15,0,0,2,0,0,4,4,6],
  #[3,1,1,4,0,0,4,4,6],
  #[13,1,0,2,0,0,4,4,6],
  #[1,2,1,4,0,0,4,4,6],
  #[13,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 12 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,10],
  #[12,0,1,0,2,0,5,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[10,0,1,3,0,0,4,3,4],
  #[19,1,1,0,0,0,3,4,6],
  #[11,1,0,3,0,0,4,2,2],
  #[20,2,0,0,0,0,2,4,6],
  #[9,2,1,2,0,0,4,4,6],
  #[1,2,0,5,0,0,4,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[5,0,0,5,0,0,4,4,6],
  #[15,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 12 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,3,6],
  #[22,0,1,0,0,0,3,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[3,2,1,4,0,0,4,4,6],
  #[18,0,1,1,0,0,4,4,6],
  #[9,1,1,3,0,0,4,2,2],
  #[21,2,0,0,0,0,2,4,6],
  #[14,0,1,2,0,0,4,4,6],
  #[5,1,1,4,0,0,4,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[11,0,1,3,0,0,4,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 12 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,12],
  #[16,2,0,0,0,1,6,4,6],
  #[6,1,1,4,0,0,4,3,4],
  #[19,2,1,0,0,0,3,4,6],
  #[13,1,1,2,0,0,4,4,6],
  #[8,0,1,4,0,0,4,3,4],
  #[21,1,1,0,0,0,3,4,6],
  #[15,0,1,2,0,0,4,4,6],
  #[7,2,0,4,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[14,2,0,2,0,0,4,4,6],
  #[10,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 12 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,12],
  #[14,1,0,0,0,2,6,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[15,2,0,2,0,0,4,4,6],
  #[8,2,1,3,0,0,4,4,6],
  #[4,2,0,5,0,0,4,4,6],
  #[23,0,0,1,0,0,4,4,6],
  #[16,0,1,2,0,0,4,4,6],
  #[11,0,0,4,0,0,4,4,6],
  #[5,0,1,5,0,0,4,4,6],
  #[21,1,0,1,0,0,4,4,6],
  #[16,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 12 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,4,8],
  #[20,0,0,2,0,0,4,4,6],
  #[12,2,0,3,0,0,4,4,6],
  #[8,1,1,4,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[20,2,0,1,0,0,4,4,6],
  #[15,1,1,2,0,0,4,4,6],
  #[12,0,0,4,0,0,4,4,6],
  #[5,2,0,5,0,0,4,3,4],
  #[23,1,1,0,0,0,3,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[13,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 12 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,12],
  #[15,0,1,0,1,1,6,4,6],
  #[5,1,1,5,0,0,4,3,4],
  #[26,0,1,0,0,0,3,4,6],
  #[22,0,1,1,0,0,4,4,6],
  #[18,0,1,2,0,0,4,4,6],
  #[14,0,1,3,0,0,4,4,6],
  #[10,0,1,4,0,0,4,4,6],
  #[7,0,1,5,0,0,4,2,2],
  #[25,2,0,0,0,0,2,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[18,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 12 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,4,8],
  #[26,0,0,1,0,0,4,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[20,1,1,0,1,0,5,4,6],
  #[18,0,0,3,0,0,4,4,6],
  #[13,1,1,3,0,0,4,4,6],
  #[10,2,0,4,0,0,4,4,6],
  #[10,0,0,5,0,0,4,4,6],
  #[6,1,1,5,0,0,4,1,1],
  #[30,0,0,0,0,0,1,3,4],
  #[25,1,1,0,0,0,3,4,6],
  #[23,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 12 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,5,10],
  #[18,0,1,0,2,0,5,4,6],
  #[13,1,0,4,0,0,4,4,6],
  #[12,0,1,4,0,0,4,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[9,1,0,5,0,0,4,4,6],
  #[8,0,1,5,0,0,4,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[5,1,0,6,0,0,4,4,6],
  #[5,0,1,6,0,0,4,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[27,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 12 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,1,2],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 12 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[24,0,1,0,0,1,6,5,8],
  #[24,0,0,1,1,0,5,5,8],
  #[23,1,1,0,1,0,5,4,6],
  #[25,0,0,2,0,0,4,5,8],
  #[28,0,0,0,1,0,5,4,6],
  #[25,2,0,1,0,0,4,4,6],
  #[29,0,0,1,0,0,4,3,4],
  #[28,1,1,0,0,0,3,2,2],
  #[28,2,0,0,0,0,2,4,6],
  #[2,2,1,6,0,0,4,4,6],
  #[8,0,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 12 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w43 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[18,0,0,1,0,2,6,5,8],
  #[16,0,0,2,2,0,5,5,8],
  #[17,0,0,3,1,0,5,5,8],
  #[19,1,1,0,2,0,5,5,8],
  #[24,0,0,0,2,0,5,5,8],
  #[25,0,0,1,1,0,5,4,6],
  #[26,0,0,2,0,0,4,4,6],
  #[26,2,0,1,0,0,4,3,4],
  #[29,1,1,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,4,6],
  #[8,2,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 12 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w44 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,10],
  #[27,0,1,0,1,0,5,4,6],
  #[29,1,0,1,0,0,4,2,2],
  #[32,1,0,0,0,0,2,4,6],
  #[7,2,0,6,0,0,4,5,8],
  #[17,0,0,2,2,0,5,5,8],
  #[21,0,0,1,2,0,5,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[25,1,1,0,1,0,5,4,6],
  #[27,2,0,1,0,0,4,2,2],
  #[30,2,0,0,0,0,2,4,6],
  #[10,0,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 12 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,12],
  #[20,2,0,0,0,2,6,5,8],
  #[21,1,1,0,2,0,5,5,8],
  #[27,0,0,1,1,0,5,4,6],
  #[28,2,0,1,0,0,4,1,1],
  #[35,0,0,0,0,0,1,5,8],
  #[17,0,0,1,3,0,5,5,8],
  #[19,0,0,3,1,0,5,5,8],
  #[26,0,0,0,2,0,5,4,6],
  #[28,0,0,2,0,0,4,3,4],
  #[30,1,1,0,0,0,3,5,8],
  #[18,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 12 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w46 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,4,8],
  #[30,0,1,1,0,0,4,1,1],
  #[36,0,0,0,0,0,1,5,8],
  #[18,0,0,1,3,0,5,5,8],
  #[21,1,0,1,2,0,5,4,6],
  #[25,0,0,3,0,0,4,4,6],
  #[30,0,1,1,0,0,4,1,1],
  #[36,0,0,0,0,0,1,5,8],
  #[18,0,0,1,3,0,5,5,8],
  #[21,1,0,1,2,0,5,4,6],
  #[25,0,0,3,0,0,4,4,6],
  #[30,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 12 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w47 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,12],
  #[24,0,1,0,1,1,6,5,8],
  #[29,0,0,1,1,0,5,3,4],
  #[32,1,1,0,0,0,3,5,8],
  #[16,0,0,3,2,0,5,5,8],
  #[24,0,0,1,2,0,5,5,8],
  #[28,1,1,0,1,0,5,2,2],
  #[33,2,0,0,0,0,2,5,8],
  #[19,0,0,1,3,0,5,5,8],
  #[23,1,1,0,2,0,5,4,6],
  #[30,0,0,2,0,0,4,1,1],
  #[39,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 12 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w49 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,6,12],
  #[27,0,1,1,0,1,6,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[20,0,0,0,4,0,5,5,8],
  #[25,1,1,0,2,0,5,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[20,0,0,0,4,0,5,5,8],
  #[25,1,1,0,2,0,5,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[20,0,0,0,4,0,5,5,8],
  #[25,1,1,0,2,0,5,4,6],
  #[33,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 12 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w50 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[19,2,0,0,0,3,6,5,8],
  #[24,0,1,1,2,0,5,5,8],
  #[33,1,0,0,1,0,5,5,8],
  #[18,0,0,2,3,0,5,5,8],
  #[26,1,1,0,2,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[20,1,0,1,3,0,5,5,8],
  #[29,0,1,1,1,0,5,2,2],
  #[38,1,0,0,0,0,2,5,8],
  #[23,0,0,2,2,0,5,5,8],
  #[32,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 12 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w51 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,5,10],
  #[32,0,0,0,2,0,5,1,1],
  #[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[22,0,0,0,4,0,5,5,8],
  #[32,0,0,0,2,0,5,1,1],
  #[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[22,0,0,0,4,0,5,5,8],
  #[33,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 12 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w52 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[21,1,1,0,1,2,6,5,8],
  #[29,0,0,2,1,0,5,5,8],
  #[16,1,0,0,5,0,5,5,8],
  #[26,0,1,1,2,0,5,4,6],
  #[36,1,0,1,0,0,4,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[32,1,1,0,1,0,5,5,8],
  #[20,0,1,0,4,0,5,5,8],
  #[30,1,0,0,2,0,5,5,8],
  #[18,0,0,0,5,0,5,5,8],
  #[27,0,0,3,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 12 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,6,12],
  #[35,1,0,0,0,1,6,5,8],
  #[19,1,1,0,4,0,5,5,8],
  #[33,0,0,0,2,0,5,5,8],
  #[17,0,0,3,3,0,5,5,8],
  #[29,1,1,0,2,0,5,1,1],
  #[43,0,0,0,0,0,1,5,8],
  #[27,0,0,3,1,0,5,3,4],
  #[38,1,1,0,0,0,3,5,8],
  #[26,0,0,2,2,0,5,4,6],
  #[35,2,0,1,0,0,4,5,8],
  #[26,0,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 12 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w54 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[26,1,0,0,1,2,6,4,6],
  #[33,0,1,2,0,0,4,5,8],
  #[22,0,0,2,3,0,5,5,8],
  #[35,0,0,1,1,0,5,5,8],
  #[22,0,1,0,4,0,5,5,8],
  #[33,1,0,1,1,0,5,5,8],
  #[20,1,1,0,4,0,5,4,6],
  #[32,0,0,3,0,0,4,5,8],
  #[19,0,1,2,3,0,5,5,8],
  #[32,0,1,1,1,0,5,5,8],
  #[22,0,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 12 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w55 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,4,8],
  #[37,0,0,2,0,0,4,5,8],
  #[24,0,0,3,2,0,5,5,8],
  #[40,0,0,0,1,0,5,5,8],
  #[27,0,0,1,3,0,5,4,6],
  #[37,2,0,1,0,0,4,5,8],
  #[26,1,1,0,3,0,5,4,6],
  #[41,0,0,1,0,0,4,5,8],
  #[28,0,0,2,2,0,5,3,4],
  #[40,1,1,0,0,0,3,5,8],
  #[31,0,0,0,3,0,5,2,2],
  #[42,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 12 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,6,12],
  #[28,0,1,0,2,1,6,4,6],
  #[38,2,0,1,0,0,4,5,8],
  #[29,0,1,0,3,0,5,3,4],
  #[43,0,1,0,0,0,3,5,8],
  #[29,0,0,3,1,0,5,5,8],
  #[19,0,1,0,5,0,5,5,8],
  #[33,0,1,0,2,0,5,5,8],
  #[20,0,0,3,3,0,5,4,6],
  #[34,0,0,3,0,0,4,5,8],
  #[24,0,1,0,4,0,5,5,8],
  #[39,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 12 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w57 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,4,8],
  #[39,2,0,1,0,0,4,5,8],
  #[30,0,0,2,2,0,5,1,1],
  #[47,0,0,0,0,0,1,5,8],
  #[32,1,1,0,2,0,5,5,8],
  #[21,0,0,3,3,0,5,5,8],
  #[38,0,0,1,1,0,5,5,8],
  #[28,0,0,0,4,0,5,4,6],
  #[39,2,0,1,0,0,4,5,8],
  #[30,0,0,2,2,0,5,1,1],
  #[47,0,0,0,0,0,1,5,8],
  #[33,1,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 12 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w60 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,6,12],
  #[38,0,0,0,0,2,6,5,8],
  #[26,0,0,0,5,0,5,5,8],
  #[43,1,0,0,1,0,5,5,8],
  #[33,1,0,0,3,0,5,5,8],
  #[24,1,0,0,5,0,5,4,6],
  #[42,0,0,2,0,0,4,5,8],
  #[32,0,0,2,2,0,5,5,8],
  #[23,0,0,2,4,0,5,5,8],
  #[42,0,1,0,1,0,5,5,8],
  #[32,0,1,0,3,0,5,5,8],
  #[24,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 12 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w61 : Array (Array ℕ) := #[#[76,0,0,0,0,0,1,6,12],
  #[24,1,1,0,1,3,6,4,6],
  #[39,0,0,3,0,0,4,5,8],
  #[30,1,0,1,3,0,5,5,8],
  #[23,0,0,1,5,0,5,4,6],
  #[40,0,1,2,0,0,4,5,8],
  #[31,1,1,0,3,0,5,5,8],
  #[24,0,1,0,5,0,5,4,6],
  #[43,0,0,2,0,0,4,5,8],
  #[34,1,0,0,3,0,5,5,8],
  #[27,0,0,0,5,0,5,4,6],
  #[45,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 12 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w62 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,6,12],
  #[38,0,0,2,0,1,6,5,8],
  #[27,0,1,2,3,0,5,2,2],
  #[48,2,0,0,0,0,2,5,8],
  #[42,0,0,0,2,0,5,5,8],
  #[30,0,0,3,2,0,5,5,8],
  #[24,0,0,1,5,0,5,5,8],
  #[44,0,1,0,1,0,5,5,8],
  #[35,1,0,0,3,0,5,5,8],
  #[26,0,1,1,4,0,5,4,6],
  #[48,0,0,1,0,0,4,5,8],
  #[38,1,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 12 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w63 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,6,12],
  #[28,0,0,2,0,3,6,4,6],
  #[45,0,0,2,0,0,4,5,8],
  #[36,0,1,1,2,0,5,5,8],
  #[30,0,0,1,4,0,5,2,2],
  #[51,1,0,0,0,0,2,4,6],
  #[41,0,0,3,0,0,4,5,8],
  #[32,0,1,2,2,0,5,5,8],
  #[26,0,0,2,4,0,5,4,6],
  #[47,1,0,1,0,0,4,5,8],
  #[38,1,1,0,2,0,5,5,8],
  #[32,1,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 12 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w66 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,5,10],
  #[46,0,0,0,2,0,5,5,8],
  #[38,0,1,0,3,0,5,5,8],
  #[32,0,0,1,4,0,5,5,8],
  #[25,0,1,1,5,0,5,4,6],
  #[50,1,0,1,0,0,4,5,8],
  #[46,0,0,0,2,0,5,5,8],
  #[38,0,1,0,3,0,5,5,8],
  #[32,0,0,1,4,0,5,5,8],
  #[25,0,1,1,5,0,5,4,6],
  #[50,1,0,1,0,0,4,5,8],
  #[47,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 12 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w67 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,6,12],
  #[35,0,0,1,0,3,6,5,8],
  #[25,0,1,0,6,0,5,4,6],
  #[50,0,1,1,0,0,4,5,8],
  #[45,1,0,0,2,0,5,5,8],
  #[39,0,1,0,3,0,5,5,8],
  #[31,0,1,2,3,0,5,5,8],
  #[27,1,0,1,5,0,5,3,4],
  #[54,0,1,0,0,0,3,4,6],
  #[46,0,1,2,0,0,4,5,8],
  #[41,1,0,1,2,0,5,5,8],
  #[36,0,1,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 12 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w70 : Array (Array ℕ) := #[#[90,0,0,0,0,0,1,4,8],
  #[52,0,0,2,0,0,4,5,8],
  #[50,0,0,0,2,0,5,5,8],
  #[43,0,0,3,1,0,5,5,8],
  #[41,0,0,1,3,0,5,5,8],
  #[35,1,1,0,4,0,5,5,8],
  #[32,0,0,2,4,0,5,5,8],
  #[30,0,0,0,6,0,5,5,8],
  #[24,0,0,3,5,0,5,4,6],
  #[54,1,0,1,0,0,4,4,6],
  #[49,0,1,2,0,0,4,5,8],
  #[48,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 12 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w71 : Array (Array ℕ) := #[#[91,0,0,0,0,0,1,6,12],
  #[41,1,0,0,0,3,6,5,8],
  #[33,0,1,0,5,0,5,5,8],
  #[31,0,0,0,6,0,5,5,8],
  #[26,1,0,1,6,0,5,3,4],
  #[56,1,1,0,0,0,3,5,8],
  #[54,1,0,0,1,0,5,4,6],
  #[49,0,0,3,0,0,4,5,8],
  #[45,0,1,2,1,0,5,5,8],
  #[43,0,0,2,2,0,5,5,8],
  #[39,0,1,1,3,0,5,5,8],
  #[38,0,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_71 : Valid 12 71 (by decide) w71 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w74 : Array (Array ℕ) := #[#[96,0,0,0,0,0,1,3,6],
  #[57,2,1,0,0,0,3,4,6],
  #[56,2,0,1,0,0,4,5,8],
  #[57,1,0,0,1,0,5,5,8],
  #[54,1,1,0,1,0,5,5,8],
  #[53,1,0,1,1,0,5,5,8],
  #[54,0,0,0,2,0,5,5,8],
  #[51,0,1,0,2,0,5,5,8],
  #[50,0,0,1,2,0,5,5,8],
  #[47,0,1,1,2,0,5,5,8],
  #[46,0,0,2,2,0,5,5,8],
  #[44,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_74 : Valid 12 74 (by decide) w74 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w75 : Array (Array ℕ) := #[#[97,0,0,0,0,0,1,6,12],
  #[48,0,0,0,1,2,6,5,8],
  #[42,0,0,2,3,0,5,5,8],
  #[40,1,1,0,4,0,5,5,8],
  #[41,0,0,1,4,0,5,5,8],
  #[38,0,0,3,3,0,5,5,8],
  #[40,0,0,0,5,0,5,5,8],
  #[37,0,0,2,4,0,5,5,8],
  #[35,1,1,0,5,0,5,5,8],
  #[36,0,0,1,5,0,5,5,8],
  #[33,0,0,3,4,0,5,5,8],
  #[36,0,0,0,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 12 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w78 : Array (Array ℕ) := #[#[101,0,0,0,0,0,1,6,12],
  #[34,1,1,0,1,4,6,5,8],
  #[30,0,0,2,6,0,5,5,8],
  #[33,0,0,0,7,0,5,5,8],
  #[31,0,0,3,5,0,5,5,8],
  #[34,0,0,1,6,0,5,5,8],
  #[33,1,1,0,6,0,5,5,8],
  #[35,0,0,2,5,0,5,5,8],
  #[38,0,0,0,6,0,5,5,8],
  #[36,0,0,3,4,0,5,5,8],
  #[39,0,0,1,5,0,5,5,8],
  #[39,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_78 : Valid 12 78 (by decide) w78 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w81 : Array (Array ℕ) := #[#[106,0,0,0,0,0,1,6,12],
  #[57,1,0,0,0,2,6,5,8],
  #[55,0,1,2,1,0,5,5,8],
  #[59,0,1,1,1,0,5,5,8],
  #[63,0,1,0,1,0,5,4,6],
  #[65,1,0,1,0,0,4,2,2],
  #[68,1,0,0,0,0,2,5,8],
  #[30,0,1,2,6,0,5,5,8],
  #[34,0,1,1,6,0,5,5,8],
  #[38,0,1,0,6,0,5,5,8],
  #[40,1,0,1,5,0,5,5,8],
  #[45,1,0,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_81 : Valid 12 81 (by decide) w81 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w82 : Array (Array ℕ) := #[#[107,0,0,0,0,0,1,6,12],
  #[41,1,0,0,1,4,6,5,8],
  #[37,1,1,0,6,0,5,5,8],
  #[41,1,0,1,5,0,5,5,8],
  #[47,0,0,0,5,0,5,5,8],
  #[49,0,1,0,4,0,5,5,8],
  #[53,0,0,1,3,0,5,5,8],
  #[55,0,1,1,2,0,5,5,8],
  #[59,0,0,2,1,0,5,4,6],
  #[61,0,1,2,0,0,4,4,6],
  #[64,2,0,1,0,0,4,2,2],
  #[70,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 12 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w85 : Array (Array ℕ) := #[#[112,0,0,0,0,0,1,6,12],
  #[62,1,0,0,1,1,6,4,6],
  #[64,0,1,2,0,0,4,3,4],
  #[69,1,1,0,0,0,3,5,8],
  #[34,1,0,1,7,0,5,5,8],
  #[41,0,0,1,6,0,5,5,8],
  #[44,0,1,2,4,0,5,5,8],
  #[50,1,1,0,4,0,5,5,8],
  #[57,0,1,0,3,0,5,5,8],
  #[62,0,0,2,1,0,5,5,8],
  #[67,1,0,0,1,0,5,5,8],
  #[31,1,1,0,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_85 : Valid 12 85 (by decide) w85 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w88 : Array (Array ℕ) := #[#[116,0,0,0,0,0,1,6,12],
  #[50,0,0,0,2,3,6,5,8],
  #[53,0,0,0,5,0,5,5,8],
  #[57,0,1,2,2,0,5,5,8],
  #[68,0,0,0,2,0,5,3,4],
  #[70,2,1,0,0,0,3,5,8],
  #[37,1,0,1,7,0,5,5,8],
  #[45,0,0,2,5,0,5,5,8],
  #[52,1,0,1,4,0,5,5,8],
  #[60,0,0,2,2,0,5,5,8],
  #[67,1,0,1,1,0,5,2,2],
  #[74,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_88 : Valid 12 88 (by decide) w88 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w91 : Array (Array ℕ) := #[#[121,0,0,0,0,0,1,6,12],
  #[70,2,0,0,0,1,6,5,8],
  #[34,0,0,3,7,0,5,5,8],
  #[44,0,1,1,6,0,5,5,8],
  #[56,0,0,0,5,0,5,5,8],
  #[64,1,0,0,3,0,5,4,6],
  #[72,0,0,2,0,0,4,5,8],
  #[38,0,1,0,8,0,5,5,8],
  #[46,1,1,0,6,0,5,5,8],
  #[55,0,1,2,3,0,5,5,8],
  #[67,0,0,1,2,0,5,4,6],
  #[75,1,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_91 : Valid 12 91 (by decide) w91 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w94 : Array (Array ℕ) := #[#[125,0,0,0,0,0,1,6,12],
  #[56,1,1,0,1,3,6,5,8],
  #[65,0,0,1,3,0,5,5,8],
  #[75,0,1,0,1,0,5,5,8],
  #[41,0,1,0,8,0,5,5,8],
  #[54,0,0,0,6,0,5,5,8],
  #[63,1,0,1,3,0,5,5,8],
  #[73,1,1,0,1,0,5,5,8],
  #[39,1,1,0,8,0,5,5,8],
  #[52,1,0,0,6,0,5,5,8],
  #[62,0,0,3,2,0,5,4,6],
  #[73,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 12 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w97 : Array (Array ℕ) := #[#[130,0,0,0,0,0,1,4,8],
  #[78,2,0,1,0,0,4,5,8],
  #[46,1,0,1,7,0,5,5,8],
  #[62,0,0,0,5,0,5,5,8],
  #[73,0,1,0,2,0,5,5,8],
  #[39,0,0,2,8,0,5,5,8],
  #[51,0,1,2,5,0,5,5,8],
  #[65,0,0,3,2,0,5,5,8],
  #[79,1,0,0,1,0,5,5,8],
  #[47,0,0,0,8,0,5,5,8],
  #[59,0,1,0,5,0,5,5,8],
  #[73,0,0,1,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_97 : Valid 12 97 (by decide) w97 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w102 : Array (Array ℕ) := #[#[137,0,0,0,0,0,1,6,12],
  #[70,0,0,0,2,2,6,6,10],
  #[83,1,0,0,0,1,6,5,8],
  #[49,0,1,0,8,0,5,5,8],
  #[65,0,1,1,4,0,5,6,10],
  #[85,0,0,0,0,1,6,5,8],
  #[49,0,0,2,7,0,5,5,8],
  #[65,0,0,3,3,0,5,5,8],
  #[81,1,1,0,1,0,5,5,8],
  #[50,1,0,0,8,0,5,5,8],
  #[66,1,0,1,4,0,5,5,8],
  #[84,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_102 : Valid 12 102 (by decide) w102 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w105 : Array (Array ℕ) := #[#[141,0,0,0,0,0,1,6,12],
  #[52,0,1,1,0,6,6,5,8],
  #[63,1,0,0,6,0,5,5,8],
  #[81,0,1,0,2,0,5,5,8],
  #[48,0,1,1,8,0,5,5,8],
  #[68,1,0,0,5,0,5,5,8],
  #[86,0,1,0,1,0,5,5,8],
  #[53,0,1,1,7,0,5,5,8],
  #[73,1,0,0,4,0,5,3,4],
  #[91,0,1,0,0,0,3,5,8],
  #[58,0,1,1,6,0,5,5,8],
  #[78,1,0,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_105 : Valid 12 105 (by decide) w105 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w110 : Array (Array ℕ) := #[#[149,0,0,0,0,0,1,6,12],
  #[79,0,0,2,0,2,6,5,8],
  #[46,0,0,1,10,0,5,5,8],
  #[68,1,0,0,6,0,5,6,10],
  #[91,1,0,0,0,1,6,5,8],
  #[60,0,0,0,8,0,5,6,10],
  #[83,0,0,0,2,1,6,5,8],
  #[48,0,1,1,9,0,5,5,8],
  #[70,1,1,0,5,0,5,4,6],
  #[92,0,1,1,0,0,4,5,8],
  #[62,0,1,0,7,0,5,6,10],
  #[86,0,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_110 : Valid 12 110 (by decide) w110 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w115 : Array (Array ℕ) := #[#[156,0,0,0,0,0,1,6,12],
  #[66,0,1,0,0,6,6,6,10],
  #[85,1,0,0,1,2,6,5,8],
  #[52,0,1,0,10,0,5,6,10],
  #[82,0,0,1,0,3,6,5,8],
  #[47,0,1,0,11,0,5,6,10],
  #[79,1,0,0,0,4,6,4,6],
  #[97,0,1,1,0,0,4,5,8],
  #[68,1,0,0,7,0,5,6,10],
  #[93,1,1,0,0,1,6,5,8],
  #[63,1,0,0,8,0,5,6,10],
  #[89,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_115 : Valid 12 115 (by decide) w115 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w120 : Array (Array ℕ) := #[#[164,0,0,0,0,0,1,6,12],
  #[95,1,0,0,0,2,6,5,8],
  #[63,1,0,0,9,0,5,6,10],
  #[93,2,0,0,0,2,6,5,8],
  #[62,0,0,2,8,0,5,6,10],
  #[94,0,1,0,0,2,6,5,8],
  #[62,0,1,0,9,0,5,6,10],
  #[92,1,1,0,0,2,6,5,8],
  #[60,1,1,0,9,0,5,6,10],
  #[93,0,0,0,2,1,6,5,8],
  #[59,0,1,2,8,0,5,6,10],
  #[94,0,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 12 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w125 : Array (Array ℕ) := #[#[171,0,0,0,0,0,1,6,12],
  #[77,0,0,2,0,5,6,6,10],
  #[104,0,0,1,0,1,6,5,8],
  #[73,0,1,1,7,0,5,5,8],
  #[106,0,1,0,1,0,5,6,10],
  #[84,1,0,0,1,4,6,3,4],
  #[107,2,1,0,0,0,3,6,10],
  #[87,0,1,0,0,4,6,5,8],
  #[53,1,0,0,12,0,5,6,10],
  #[91,0,0,0,1,3,6,5,8],
  #[57,0,1,0,11,0,5,6,10],
  #[93,2,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_125 : Valid 12 125 (by decide) w125 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w130 : Array (Array ℕ) := #[#[179,0,0,0,0,0,1,5,10],
  #[109,0,0,0,2,0,5,6,10],
  #[88,1,0,0,0,5,6,3,4],
  #[116,0,1,0,0,0,3,6,10],
  #[91,1,1,0,1,3,6,5,8],
  #[59,0,1,2,10,0,5,6,10],
  #[99,0,0,2,0,2,6,5,8],
  #[68,0,0,3,8,0,5,6,10],
  #[108,0,0,0,1,1,6,6,10],
  #[86,0,0,1,0,5,6,4,6],
  #[111,2,0,1,0,0,4,6,10],
  #[91,1,1,0,0,4,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_130 : Valid 12 130 (by decide) w130 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w137 : Array (Array ℕ) := #[#[189,0,0,0,0,0,1,6,12],
  #[92,0,0,0,2,4,6,5,8],
  #[59,0,1,0,13,0,5,6,10],
  #[104,0,0,0,2,2,6,6,10],
  #[83,0,1,0,1,6,6,5,8],
  #[116,0,0,0,2,0,5,6,10],
  #[94,0,1,0,1,4,6,5,8],
  #[63,0,0,1,12,0,5,6,10],
  #[106,0,1,0,1,2,6,6,10],
  #[87,0,0,1,0,6,6,5,8],
  #[118,0,1,0,1,0,5,6,10],
  #[99,0,0,1,0,4,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_137 : Valid 12 137 (by decide) w137 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w144 : Array (Array ℕ) := #[#[200,0,0,0,0,0,1,3,6],
  #[128,1,1,0,0,0,3,6,10],
  #[108,0,1,1,0,3,6,6,10],
  #[88,1,1,0,1,6,6,5,8],
  #[126,1,0,0,1,0,5,6,10],
  #[107,1,0,0,0,4,6,6,10],
  #[88,0,0,1,0,7,6,6,10],
  #[124,0,1,0,0,1,6,6,10],
  #[102,0,1,0,2,3,6,6,10],
  #[84,0,1,0,1,7,6,6,10],
  #[122,0,0,0,1,1,6,6,10],
  #[104,0,0,0,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_144 : Valid 12 144 (by decide) w144 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w151 : Array (Array ℕ) := #[#[210,0,0,0,0,0,1,6,12],
  #[109,1,0,0,1,4,6,6,10],
  #[91,0,1,0,1,7,6,6,10],
  #[134,0,0,0,0,1,6,6,10],
  #[112,2,0,0,0,4,6,6,10],
  #[94,1,1,0,0,7,6,4,6],
  #[136,0,0,1,0,0,4,6,10],
  #[115,0,1,0,2,2,6,6,10],
  #[99,0,0,0,1,6,6,6,10],
  #[79,0,0,2,0,9,6,6,10],
  #[118,1,1,0,1,2,6,6,10],
  #[103,1,0,0,0,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_151 : Valid 12 151 (by decide) w151 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w160 : Array (Array ℕ) := #[#[223,0,0,0,0,0,1,6,12],
  #[89,0,1,1,0,9,6,6,10],
  #[135,0,1,0,1,1,6,6,10],
  #[118,1,0,0,1,4,6,6,10],
  #[100,0,1,1,0,7,6,6,10],
  #[84,1,0,1,0,10,6,6,10],
  #[130,1,0,0,1,2,6,6,10],
  #[112,0,1,1,0,5,6,6,10],
  #[96,1,0,1,0,8,6,5,8],
  #[142,1,0,0,1,0,5,6,10],
  #[124,0,1,1,0,3,6,6,10],
  #[108,1,0,1,0,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_160 : Valid 12 160 (by decide) w160 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w169 : Array (Array ℕ) := #[#[237,0,0,0,0,0,1,6,12],
  #[130,1,1,0,1,3,6,6,10],
  #[115,0,1,0,2,5,6,6,10],
  #[101,2,0,0,0,9,6,4,6],
  #[150,2,0,1,0,0,4,6,10],
  #[136,2,0,0,0,3,6,6,10],
  #[121,1,0,0,1,5,6,6,10],
  #[106,0,0,0,2,7,6,6,10],
  #[89,1,1,0,1,10,6,6,10],
  #[142,0,0,0,2,1,6,6,10],
  #[124,1,1,0,1,4,6,6,10],
  #[110,0,1,0,2,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_169 : Valid 12 169 (by decide) w169 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w178 : Array (Array ℕ) := #[#[250,0,0,0,0,0,1,6,12],
  #[109,0,0,1,0,9,6,6,10],
  #[95,1,0,0,1,11,6,6,10],
  #[150,1,1,0,0,2,6,6,10],
  #[136,0,1,1,0,4,6,6,10],
  #[121,1,1,0,1,6,6,6,10],
  #[108,1,1,0,0,9,6,6,10],
  #[95,0,1,1,0,11,6,6,10],
  #[151,2,0,0,0,2,6,6,10],
  #[137,1,0,1,0,4,6,6,10],
  #[123,0,0,2,0,6,6,6,10],
  #[110,2,0,0,0,9,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_178 : Valid 12 178 (by decide) w178 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w189 : Array (Array ℕ) := #[#[267,0,0,0,0,0,1,6,12],
  #[160,0,0,0,0,3,6,6,10],
  #[148,0,0,0,0,5,6,6,10],
  #[136,0,0,0,0,7,6,6,10],
  #[124,0,0,0,0,9,6,6,10],
  #[113,0,0,0,0,11,6,4,6],
  #[172,1,0,1,0,0,4,6,10],
  #[160,1,0,1,0,2,6,6,10],
  #[148,1,0,1,0,4,6,6,10],
  #[136,1,0,1,0,6,6,6,10],
  #[124,1,0,1,0,8,6,6,10],
  #[113,1,0,1,0,10,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_189 : Valid 12 189 (by decide) w189 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w202 : Array (Array ℕ) := #[#[286,0,0,0,0,0,1,6,12],
  #[133,2,0,0,0,9,6,6,10],
  #[124,1,0,0,1,10,6,6,10],
  #[116,0,0,0,2,11,6,4,6],
  #[183,2,0,1,0,0,4,6,10],
  #[175,2,0,0,0,2,6,6,10],
  #[166,1,0,0,1,3,6,6,10],
  #[157,0,0,0,2,4,6,6,10],
  #[145,1,1,0,1,6,6,6,10],
  #[136,0,1,0,2,7,6,6,10],
  #[127,2,0,0,0,10,6,6,10],
  #[119,1,0,0,1,11,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_202 : Valid 12 202 (by decide) w202 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w217 : Array (Array ℕ) := #[#[309,0,0,0,0,0,1,6,12],
  #[193,1,0,0,1,1,6,6,10],
  #[186,0,1,0,1,2,6,6,10],
  #[182,0,0,0,0,4,6,6,10],
  #[172,2,0,0,0,5,6,6,10],
  #[165,1,1,0,0,6,6,6,10],
  #[160,0,0,1,0,7,6,6,10],
  #[151,0,1,0,2,7,6,6,10],
  #[147,0,0,0,1,9,6,6,10],
  #[138,0,0,2,0,10,6,6,10],
  #[130,1,1,0,1,11,6,6,10],
  #[127,1,0,0,0,13,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_217 : Valid 12 217 (by decide) w217 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w234 : Array (Array ℕ) := #[#[334,0,0,0,0,0,1,6,12],
  #[170,0,0,0,1,8,6,6,10],
  #[164,1,1,0,0,9,6,6,10],
  #[161,0,1,0,1,9,6,6,10],
  #[157,1,0,1,0,10,6,6,10],
  #[155,1,0,0,0,11,6,6,10],
  #[152,0,0,0,1,11,6,6,10],
  #[146,1,1,0,0,12,6,6,10],
  #[143,0,1,0,1,12,6,6,10],
  #[139,1,0,1,0,13,6,6,10],
  #[137,1,0,0,0,14,6,6,10],
  #[135,0,0,0,1,14,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_234 : Valid 12 234 (by decide) w234 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w253 : Array (Array ℕ) := #[#[363,0,0,0,0,0,1,1,2],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_253 : Valid 12 253 (by decide) w253 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w276 : Array (Array ℕ) := #[#[397,0,0,0,0,0,1,6,12],
  #[215,1,0,0,0,8,6,6,10],
  #[219,0,0,0,2,6,6,6,10],
  #[222,0,1,1,0,6,6,6,10],
  #[227,0,1,0,1,5,6,6,10],
  #[231,2,0,0,0,5,6,6,10],
  #[237,0,0,1,0,4,6,6,10],
  #[242,0,0,0,1,3,6,6,10],
  #[243,1,1,0,1,2,6,6,10],
  #[250,0,1,0,0,2,6,6,10],
  #[253,1,0,1,0,1,6,5,8],
  #[258,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_276 : Valid 12 276 (by decide) w276 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w305 : Array (Array ℕ) := #[#[440,0,0,0,0,0,1,6,12],
  #[184,0,0,2,0,17,6,6,10],
  #[194,2,0,0,0,16,6,6,10],
  #[204,1,0,1,0,14,6,6,10],
  #[214,0,0,2,0,12,6,6,10],
  #[224,2,0,0,0,11,6,6,10],
  #[234,1,0,1,0,9,6,6,10],
  #[244,0,0,2,0,7,6,6,10],
  #[254,2,0,0,0,6,6,6,10],
  #[264,1,0,1,0,4,6,6,10],
  #[274,0,0,2,0,2,6,6,10],
  #[284,2,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_305 : Valid 12 305 (by decide) w305 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w338 : Array (Array ℕ) := #[#[490,0,0,0,0,0,1,6,12],
  #[281,2,0,0,0,7,6,6,10],
  #[299,0,0,1,0,4,6,6,10],
  #[315,0,0,0,1,1,6,6,10],
  #[197,0,0,1,0,21,6,6,10],
  #[214,0,0,0,1,18,6,6,10],
  #[227,1,1,0,1,15,6,6,10],
  #[246,0,1,0,0,13,6,6,10],
  #[261,1,0,1,0,10,6,6,10],
  #[278,1,0,0,1,7,6,6,10],
  #[297,0,0,0,0,5,6,6,10],
  #[310,1,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_338 : Valid 12 338 (by decide) w338 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w379 : Array (Array ℕ) := #[#[551,0,0,0,0,0,1,6,12],
  #[250,2,0,0,0,19,6,6,10],
  #[276,1,0,0,0,15,6,6,10],
  #[302,0,0,0,0,11,6,6,10],
  #[322,1,1,0,1,6,6,6,10],
  #[347,0,1,0,1,2,6,6,10],
  #[224,0,0,0,0,24,6,6,10],
  #[244,1,1,0,1,19,6,6,10],
  #[270,0,1,0,1,15,6,6,10],
  #[294,0,0,2,0,11,6,6,10],
  #[319,1,0,0,1,7,6,6,10],
  #[345,0,0,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_379 : Valid 12 379 (by decide) w379 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w430 : Array (Array ℕ) := #[#[628,0,0,0,0,0,1,6,12],
  #[381,1,0,0,1,5,6,6,10],
  #[244,0,1,1,0,28,6,6,10],
  #[279,0,1,0,1,22,6,6,10],
  #[313,2,0,0,0,17,6,6,10],
  #[349,0,0,1,0,11,6,6,10],
  #[383,0,0,0,1,5,6,6,10],
  #[244,0,1,0,2,27,6,6,10],
  #[279,0,0,2,0,22,6,6,10],
  #[315,1,0,0,0,17,6,6,10],
  #[349,0,0,0,2,10,6,6,10],
  #[382,0,1,1,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_430 : Valid 12 430 (by decide) w430 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w499 : Array (Array ℕ) := #[#[731,0,0,0,0,0,1,6,12],
  #[359,0,1,0,0,21,6,6,10],
  #[407,0,1,0,0,13,6,6,10],
  #[454,0,1,0,0,5,6,6,10],
  #[304,0,0,1,0,30,6,6,10],
  #[352,0,0,1,0,22,6,6,10],
  #[400,0,0,1,0,14,6,6,10],
  #[447,0,0,1,0,6,6,6,10],
  #[295,0,1,1,0,31,6,6,10],
  #[343,0,1,1,0,23,6,6,10],
  #[391,0,1,1,0,15,6,6,10],
  #[439,0,1,1,0,7,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_499 : Valid 12 499 (by decide) w499 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w590 : Array (Array ℕ) := #[#[868,0,0,0,0,0,1,6,12],
  #[556,2,0,0,0,3,6,6,10],
  #[389,0,0,1,0,31,6,6,10],
  #[455,0,0,1,0,20,6,6,10],
  #[520,0,0,1,0,9,6,6,10],
  #[352,0,0,0,1,37,6,6,10],
  #[418,0,0,0,1,26,6,6,10],
  #[484,0,0,0,1,15,6,6,10],
  #[549,0,0,0,1,4,6,6,10],
  #[377,1,1,0,1,32,6,6,10],
  #[443,1,1,0,1,21,6,6,10],
  #[509,1,1,0,1,10,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_590 : Valid 12 590 (by decide) w590 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w725 : Array (Array ℕ) := #[#[1070,0,0,0,0,0,1,6,12],
  #[562,1,0,0,0,25,6,6,10],
  #[652,0,1,1,0,9,6,6,10],
  #[458,0,0,1,0,42,6,6,10],
  #[548,1,1,0,1,26,6,6,10],
  #[641,1,0,1,0,11,6,6,10],
  #[445,1,1,0,0,44,6,6,10],
  #[538,0,0,2,0,28,6,6,10],
  #[631,0,0,0,2,12,6,6,10],
  #[434,2,0,0,0,46,6,6,10],
  #[529,0,0,0,1,30,6,6,10],
  #[621,0,1,0,0,15,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_725 : Valid 12 725 (by decide) w725 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w934 : Array (Array ℕ) := #[#[1383,0,0,0,0,0,1,6,12],
  #[562,1,0,0,1,59,6,6,10],
  #[697,0,0,0,2,36,6,6,10],
  #[828,1,1,0,1,14,6,6,10],
  #[592,1,0,0,1,54,6,6,10],
  #[727,0,0,0,2,31,6,6,10],
  #[858,1,1,0,1,9,6,6,10],
  #[622,1,0,0,1,49,6,6,10],
  #[757,0,0,0,2,26,6,6,10],
  #[888,1,1,0,1,4,6,6,10],
  #[652,1,0,0,1,44,6,6,10],
  #[787,0,0,0,2,21,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_934 : Valid 12 934 (by decide) w934 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1311 : Array (Array ℕ) := #[#[1949,0,0,0,0,0,1,6,12],
  #[1086,1,1,0,1,34,6,1,1],
  #[1299,0,0,0,0,0,1,6,10],
  #[984,0,0,1,0,52,6,6,10],
  #[1191,1,0,1,0,17,6,6,10],
  #[878,0,1,0,1,69,6,6,10],
  #[1086,1,1,0,1,34,6,1,1],
  #[1299,0,0,0,0,0,1,6,10],
  #[984,0,0,1,0,52,6,6,10],
  #[1191,1,0,1,0,17,6,6,10],
  #[878,0,1,0,1,69,6,6,10],
  #[1086,1,1,0,1,34,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1311 : Valid 12 1311 (by decide) w1311 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w2194 : Array (Array ℕ) := #[#[3273,0,0,0,0,0,1,6,12],
  #[1443,0,0,2,0,122,6,6,10],
  #[1828,1,0,1,0,58,6,6,10],
  #[1339,0,0,0,2,139,6,6,10],
  #[1727,0,0,0,0,76,6,6,10],
  #[2111,0,0,0,1,11,6,6,10],
  #[1618,0,1,0,2,92,6,6,10],
  #[2005,0,1,0,0,29,6,6,10],
  #[1515,1,0,0,0,111,6,6,10],
  #[1899,1,0,0,1,46,6,6,10],
  #[1408,0,1,1,0,128,6,6,10],
  #[1794,1,1,0,0,64,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_2194 : Valid 12 2194 (by decide) w2194 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w6601 : Array (Array ℕ) := #[#[9884,0,0,0,0,0,1,6,12],
  #[5848,0,1,0,0,123,6,6,10],
  #[4478,0,0,0,0,352,6,6,10],
  #[5741,0,0,2,0,140,6,6,10],
  #[4369,0,1,1,0,369,6,6,10],
  #[5637,0,0,1,0,158,6,6,10],
  #[4265,0,1,0,0,387,6,6,10],
  #[5533,0,0,0,0,176,6,6,10],
  #[4158,0,0,2,0,404,6,6,10],
  #[5424,0,1,1,0,193,6,6,10],
  #[4054,0,0,1,0,422,6,6,10],
  #[5321,0,1,0,0,211,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_6601 : Valid 12 6601 (by decide) w6601 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_25

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w31 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,10],
  #[11,0,0,0,2,0,5,5,8],
  #[8,0,1,0,2,0,5,5,8],
  #[7,0,0,1,2,0,5,5,8],
  #[5,0,1,1,2,0,5,2,2],
  #[17,2,0,0,0,0,2,3,4],
  #[14,2,1,0,0,0,3,4,6],
  #[13,2,0,1,0,0,4,5,8],
  #[14,1,0,0,1,0,5,5,8],
  #[11,1,1,0,1,0,5,5,8],
  #[10,1,0,1,1,0,5,5,8],
  #[11,0,0,0,2,0,5,5,8],
  #[8,0,1,0,2,0,5,5,8],
  #[7,0,0,1,2,0,5,5,8],
  #[6,0,1,1,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 15 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w32 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,1,2],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[23,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 15 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,8],
  #[15,0,0,2,0,0,4,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[19,0,0,1,0,0,4,3,4],
  #[19,0,1,0,0,0,3,5,8],
  #[5,0,0,2,2,0,5,5,8],
  #[6,0,1,1,2,0,5,5,8],
  #[9,0,0,1,2,0,5,5,8],
  #[10,0,1,0,2,0,5,5,8],
  #[13,0,0,0,2,0,5,5,8],
  #[12,1,0,1,1,0,5,5,8],
  #[13,1,1,0,1,0,5,5,8],
  #[16,1,0,0,1,0,5,4,6],
  #[15,2,0,1,0,0,4,3,4],
  #[17,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 15 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,12],
  #[11,0,1,1,0,1,6,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[16,0,0,2,0,0,4,4,6],
  #[20,0,0,1,0,0,4,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[8,1,0,1,2,0,5,5,8],
  #[12,1,0,0,2,0,5,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[17,0,1,1,0,0,4,3,4],
  #[20,0,1,0,0,0,3,5,8],
  #[9,0,0,0,3,0,5,5,8],
  #[9,1,1,0,2,0,5,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[17,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 15 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w35 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,3,6],
  #[19,1,1,0,0,0,3,5,8],
  #[8,0,1,1,2,0,5,5,8],
  #[15,0,0,0,2,0,5,5,8],
  #[18,1,0,0,1,0,5,2,2],
  #[20,2,0,0,0,0,2,5,8],
  #[9,1,0,1,2,0,5,4,6],
  #[13,0,0,3,0,0,4,4,6],
  #[17,0,1,1,0,0,4,5,8],
  #[5,1,1,0,3,0,5,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[16,0,0,1,1,0,5,4,6],
  #[18,1,0,1,0,0,4,5,8],
  #[7,0,0,2,2,0,5,5,8],
  #[13,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 15 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,6,12],
  #[16,2,0,0,0,1,6,3,4],
  #[18,2,1,0,0,0,3,5,8],
  #[9,0,0,3,1,0,5,5,8],
  #[17,0,0,1,1,0,5,3,4],
  #[20,1,1,0,0,0,3,5,8],
  #[10,1,0,1,2,0,5,4,6],
  #[15,0,1,2,0,0,4,3,4],
  #[22,0,1,0,0,0,3,5,8],
  #[12,0,0,1,2,0,5,5,8],
  #[16,1,1,0,1,0,5,2,2],
  #[21,2,0,0,0,0,2,5,8],
  #[10,0,1,2,1,0,5,5,8],
  #[18,0,1,0,1,0,5,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 15 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w37 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,12],
  #[15,0,0,0,0,2,6,5,8],
  #[16,1,1,0,1,0,5,5,8],
  #[7,1,1,0,3,0,5,4,6],
  #[15,0,0,3,0,0,4,2,2],
  #[22,2,0,0,0,0,2,5,8],
  #[14,0,0,2,1,0,5,4,6],
  #[22,0,0,1,0,0,4,5,8],
  #[13,0,0,1,2,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[16,1,1,0,1,0,5,5,8],
  #[7,1,1,0,3,0,5,4,6],
  #[15,0,0,3,0,0,4,2,2],
  #[24,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 15 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,8],
  #[20,0,1,1,0,0,4,5,8],
  #[12,1,0,1,2,0,5,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[14,0,0,1,2,0,5,4,6],
  #[21,1,0,1,0,0,4,5,8],
  #[12,0,1,2,1,0,5,4,6],
  #[23,0,0,1,0,0,4,5,8],
  #[13,1,1,0,2,0,5,3,4],
  #[20,2,1,0,0,0,3,5,8],
  #[15,0,1,0,2,0,5,3,4],
  #[22,1,1,0,0,0,3,5,8],
  #[15,0,0,2,1,0,5,3,4],
  #[24,0,1,0,0,0,3,5,8],
  #[17,1,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 15 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,6,12],
  #[16,0,1,1,0,1,6,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[9,1,1,0,3,0,5,4,6],
  #[20,0,0,2,0,0,4,5,8],
  #[12,0,0,3,1,0,5,4,6],
  #[24,0,0,1,0,0,4,5,8],
  #[16,0,0,2,1,0,5,1,1],
  #[28,0,0,0,0,0,1,5,8],
  #[19,0,0,1,1,0,5,5,8],
  #[11,0,0,2,2,0,5,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[15,0,0,1,2,0,5,3,4],
  #[24,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 15 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w40 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,1,2],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[23,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 15 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,12],
  #[20,2,0,0,0,1,6,5,8],
  #[13,0,0,3,1,0,5,5,8],
  #[9,0,1,1,3,0,5,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[18,1,0,0,2,0,5,5,8],
  #[13,0,0,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[20,1,1,0,1,0,5,5,8],
  #[14,0,1,2,1,0,5,5,8],
  #[12,0,0,1,3,0,5,4,6],
  #[24,1,0,1,0,0,4,4,6],
  #[18,0,0,3,0,0,4,5,8],
  #[13,0,1,1,2,0,5,5,8],
  #[12,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 15 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,12],
  #[15,1,1,0,0,2,6,2,2],
  #[27,2,0,0,0,0,2,5,8],
  #[24,1,0,0,1,0,5,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[14,0,1,1,2,0,5,5,8],
  #[10,0,0,3,2,0,5,4,6],
  #[27,0,0,1,0,0,4,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[16,1,1,0,2,0,5,5,8],
  #[14,0,1,0,3,0,5,2,2],
  #[29,1,0,0,0,0,2,5,8],
  #[26,0,0,0,1,0,5,5,8],
  #[19,0,1,1,1,0,5,5,8],
  #[15,0,0,3,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 15 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w43 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,4,8],
  #[25,0,1,1,0,0,4,4,6],
  #[21,0,1,2,0,0,4,5,8],
  #[20,1,0,0,2,0,5,5,8],
  #[16,1,0,1,2,0,5,5,8],
  #[14,0,1,0,3,0,5,5,8],
  #[11,0,1,1,3,0,5,3,4],
  #[29,0,1,0,0,0,3,4,6],
  #[25,0,1,1,0,0,4,4,6],
  #[21,0,1,2,0,0,4,5,8],
  #[20,1,0,0,2,0,5,5,8],
  #[16,1,0,1,2,0,5,5,8],
  #[14,0,1,0,3,0,5,5,8],
  #[11,0,1,1,3,0,5,3,4],
  #[30,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 15 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w44 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[19,0,1,0,1,1,6,5,8],
  #[15,0,0,2,2,0,5,5,8],
  #[14,0,0,1,3,0,5,5,8],
  #[14,0,0,0,4,0,5,2,2],
  #[31,1,0,0,0,0,2,3,4],
  #[26,2,1,0,0,0,3,4,6],
  #[26,0,1,1,0,0,4,5,8],
  #[25,0,1,0,1,0,5,5,8],
  #[22,1,0,1,1,0,5,5,8],
  #[21,1,0,0,2,0,5,5,8],
  #[17,0,1,2,1,0,5,5,8],
  #[16,0,1,1,2,0,5,5,8],
  #[15,0,1,0,3,0,5,5,8],
  #[13,1,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 15 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,2,4],
  #[30,2,0,0,0,0,2,3,4],
  #[31,0,1,0,0,0,3,3,4],
  #[29,1,1,0,0,0,3,3,4],
  #[27,2,1,0,0,0,3,4,6],
  #[30,0,0,1,0,0,4,4,6],
  #[28,1,0,1,0,0,4,4,6],
  #[26,2,0,1,0,0,4,4,6],
  #[27,0,1,1,0,0,4,5,8],
  #[29,0,0,0,1,0,5,5,8],
  #[27,1,0,0,1,0,5,4,6],
  #[26,0,0,2,0,0,4,5,8],
  #[26,0,1,0,1,0,5,5,8],
  #[24,1,1,0,1,0,5,6,10],
  #[29,0,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 15 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w46 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,10],
  #[25,0,0,0,2,0,5,6,10],
  #[26,0,1,0,0,1,6,6,10],
  #[27,1,0,0,0,1,6,5,8],
  #[25,1,1,0,1,0,5,4,6],
  #[27,0,0,2,0,0,4,5,8],
  #[30,0,0,0,1,0,5,4,6],
  #[27,2,0,1,0,0,4,4,6],
  #[31,0,0,1,0,0,4,3,4],
  #[30,1,1,0,0,0,3,2,2],
  #[30,2,0,0,0,0,2,5,8],
  #[9,0,1,2,3,0,5,5,8],
  #[12,0,1,0,4,0,5,5,8],
  #[13,1,0,0,4,0,5,5,8],
  #[15,0,1,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 15 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w47 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,12],
  #[19,0,0,0,1,2,6,6,10],
  #[20,0,0,1,0,2,6,6,10],
  #[20,2,0,0,0,2,6,6,10],
  #[22,0,1,0,1,1,6,6,10],
  #[23,0,1,1,0,1,6,5,8],
  #[26,0,0,0,2,0,5,6,10],
  #[28,1,0,0,0,1,6,4,6],
  #[28,0,0,2,0,0,4,4,6],
  #[28,2,0,1,0,0,4,3,4],
  #[31,1,1,0,0,0,3,1,1],
  #[35,0,0,0,0,0,1,5,8],
  #[13,0,0,2,3,0,5,5,8],
  #[14,0,0,3,2,0,5,5,8],
  #[17,1,1,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 15 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w48 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,5,10],
  #[29,0,1,0,1,0,5,4,6],
  #[32,0,0,1,0,0,4,5,8],
  #[13,0,0,1,4,0,5,6,10],
  #[18,0,1,1,0,2,6,6,10],
  #[21,2,0,0,0,2,6,6,10],
  #[26,0,0,0,1,1,6,6,10],
  #[28,0,1,0,0,1,6,5,8],
  #[30,1,0,0,1,0,5,3,4],
  #[31,1,1,0,0,0,3,5,8],
  #[12,1,1,0,4,0,5,6,10],
  #[19,1,0,1,0,2,6,6,10],
  #[25,0,0,0,0,2,6,5,8],
  #[24,0,1,0,2,0,5,6,10],
  #[30,1,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 15 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w49 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,12],
  #[23,0,1,0,0,2,6,5,8],
  #[25,0,1,0,2,0,5,5,8],
  #[30,0,1,0,1,0,5,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[16,1,0,0,4,0,5,6,10],
  #[24,1,0,0,0,2,6,6,10],
  #[28,0,0,1,0,1,6,5,8],
  #[31,1,0,0,1,0,5,2,2],
  #[35,1,0,0,0,0,2,5,8],
  #[16,0,1,1,3,0,5,6,10],
  #[22,1,1,0,1,1,6,6,10],
  #[27,1,1,0,0,1,6,4,6],
  #[30,0,1,1,0,0,4,5,8],
  #[14,1,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 15 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w50 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,4,8],
  #[32,1,0,1,0,0,4,5,8],
  #[14,1,1,0,4,0,5,6,10],
  #[23,2,0,0,0,2,6,5,8],
  #[29,0,0,0,2,0,5,4,6],
  #[30,2,0,1,0,0,4,6,10],
  #[21,0,0,0,0,3,6,6,10],
  #[24,0,1,0,0,2,6,6,10],
  #[29,0,0,1,0,1,6,4,6],
  #[31,0,1,1,0,0,4,5,8],
  #[15,0,0,1,4,0,5,6,10],
  #[22,1,1,0,0,2,6,6,10],
  #[27,1,0,1,0,1,6,5,8],
  #[33,0,0,0,1,0,5,5,8],
  #[14,1,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 15 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w51 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,6,12],
  #[26,0,1,0,1,1,6,5,8],
  #[31,0,1,0,1,0,5,6,10],
  #[19,0,1,0,0,3,6,6,10],
  #[25,0,1,0,0,2,6,6,10],
  #[31,0,1,0,0,1,6,3,4],
  #[36,0,1,0,0,0,3,6,10],
  #[21,0,1,0,2,1,6,5,8],
  #[27,0,1,0,2,0,5,4,6],
  #[31,2,0,1,0,0,4,6,10],
  #[20,0,1,0,1,2,6,6,10],
  #[26,0,1,0,1,1,6,5,8],
  #[31,0,1,0,1,0,5,6,10],
  #[19,0,1,0,0,3,6,6,10],
  #[26,0,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 15 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w52 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[19,0,0,0,2,2,6,6,10],
  #[25,2,0,0,0,2,6,5,8],
  #[30,1,1,0,1,0,5,6,10],
  #[19,2,0,0,0,3,6,6,10],
  #[25,1,1,0,1,1,6,5,8],
  #[33,1,0,0,1,0,5,6,10],
  #[19,1,1,0,1,2,6,6,10],
  #[28,1,0,0,1,1,6,4,6],
  #[32,2,0,1,0,0,4,6,10],
  #[22,1,0,0,1,2,6,5,8],
  #[28,0,1,0,2,0,5,3,4],
  #[33,2,1,0,0,0,3,6,10],
  #[22,0,1,0,2,1,6,5,8],
  #[32,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 15 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w53 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,6,12],
  #[31,0,0,1,0,1,6,6,10],
  #[18,1,0,1,0,3,6,6,10],
  #[28,1,0,0,0,2,6,5,8],
  #[36,0,0,0,1,0,5,6,10],
  #[23,1,0,0,1,2,6,5,8],
  #[31,0,0,0,2,0,5,6,10],
  #[20,0,0,1,0,3,6,6,10],
  #[30,0,0,0,0,2,6,4,6],
  #[34,0,1,1,0,0,4,6,10],
  #[25,0,0,0,1,2,6,6,10],
  #[30,1,1,0,0,1,6,6,10],
  #[20,0,0,0,2,2,6,6,10],
  #[26,1,1,0,1,1,6,4,6],
  #[35,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 15 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w54 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[25,0,0,0,0,3,6,6,10],
  #[30,1,0,1,0,1,6,6,10],
  #[19,1,0,1,0,3,6,6,10],
  #[27,1,1,0,1,1,6,4,6],
  #[38,0,0,1,0,0,4,6,10],
  #[27,0,0,1,0,2,6,5,8],
  #[34,0,1,0,1,0,5,6,10],
  #[23,0,1,0,1,2,6,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[21,0,0,0,2,2,6,6,10],
  #[29,0,0,2,0,1,6,3,4],
  #[37,1,1,0,0,0,3,6,10],
  #[26,1,1,0,0,2,6,5,8],
  #[36,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 15 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w55 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,6,12],
  #[37,0,0,0,0,1,6,6,10],
  #[24,0,1,0,1,2,6,6,10],
  #[33,2,0,0,0,1,6,6,10],
  #[26,0,0,0,0,3,6,6,10],
  #[32,1,1,0,0,1,6,6,10],
  #[22,2,0,0,0,3,6,6,10],
  #[33,0,0,1,0,1,6,6,10],
  #[21,1,1,0,0,3,6,5,8],
  #[30,0,1,0,2,0,5,6,10],
  #[22,0,0,1,0,3,6,6,10],
  #[32,0,0,0,1,1,6,6,10],
  #[19,0,1,0,2,2,6,6,10],
  #[30,0,0,2,0,1,6,2,2],
  #[42,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 15 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[26,0,1,1,0,2,6,5,8],
  #[39,0,0,0,1,0,5,6,10],
  #[29,0,0,1,0,2,6,4,6],
  #[38,1,0,1,0,0,4,6,10],
  #[30,0,1,0,0,2,6,3,4],
  #[39,1,1,0,0,0,3,6,10],
  #[33,0,0,0,0,2,6,2,2],
  #[42,1,0,0,0,0,2,6,10],
  #[30,0,0,2,0,1,6,6,10],
  #[20,0,1,0,2,2,6,6,10],
  #[31,0,1,1,0,1,6,6,10],
  #[23,0,0,0,2,2,6,6,10],
  #[34,0,0,1,0,1,6,6,10],
  #[24,2,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 15 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w57 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,4,8],
  #[37,2,0,1,0,0,4,6,10],
  #[30,2,0,0,0,2,6,1,1],
  #[45,0,0,0,0,0,1,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[25,0,1,0,0,3,6,6,10],
  #[37,1,0,0,0,1,6,6,10],
  #[29,0,0,0,1,2,6,4,6],
  #[37,2,0,1,0,0,4,6,10],
  #[30,2,0,0,0,2,6,1,1],
  #[45,0,0,0,0,0,1,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[25,0,1,0,0,3,6,6,10],
  #[37,1,0,0,0,1,6,6,10],
  #[30,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 15 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w58 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,6,12],
  #[31,0,1,0,0,2,6,6,10],
  #[24,0,0,0,1,3,6,5,8],
  #[36,0,0,0,2,0,5,6,10],
  #[27,0,0,2,0,2,6,4,6],
  #[40,1,0,1,0,0,4,6,10],
  #[30,1,1,0,1,1,6,6,10],
  #[25,0,0,1,0,3,6,6,10],
  #[38,1,0,0,0,1,6,6,10],
  #[28,0,1,0,2,1,6,3,4],
  #[43,0,1,0,0,0,3,6,10],
  #[35,0,0,0,1,1,6,6,10],
  #[25,2,0,0,0,3,6,4,6],
  #[38,0,0,2,0,0,4,6,10],
  #[31,1,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 15 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w59 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,2,4],
  #[45,1,0,0,0,0,2,6,10],
  #[37,0,0,1,0,1,6,6,10],
  #[29,1,0,0,1,2,6,3,4],
  #[44,0,1,0,0,0,3,5,8],
  #[34,0,1,0,2,0,5,6,10],
  #[28,0,1,0,1,2,6,3,4],
  #[40,2,1,0,0,0,3,6,10],
  #[36,0,0,0,1,1,6,6,10],
  #[30,0,0,0,0,3,6,4,6],
  #[41,1,0,1,0,0,4,6,10],
  #[33,0,0,2,0,1,6,6,10],
  #[26,2,0,0,0,3,6,4,6],
  #[40,0,1,1,0,0,4,6,10],
  #[33,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 15 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w60 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,6,12],
  #[32,1,1,0,1,1,6,6,10],
  #[28,0,1,0,0,3,6,4,6],
  #[40,2,0,1,0,0,4,6,10],
  #[34,0,0,2,0,1,6,6,10],
  #[29,1,0,0,0,3,6,4,6],
  #[44,0,0,1,0,0,4,6,10],
  #[37,0,0,0,1,1,6,6,10],
  #[27,1,1,0,1,2,6,3,4],
  #[43,1,1,0,0,0,3,5,8],
  #[35,0,1,0,2,0,5,6,10],
  #[29,0,0,2,0,2,6,2,2],
  #[44,2,0,0,0,0,2,6,10],
  #[38,0,0,1,0,1,6,6,10],
  #[32,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 15 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w61 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[25,1,0,0,1,3,6,5,8],
  #[41,0,1,0,1,0,5,6,10],
  #[37,0,0,0,0,2,6,6,10],
  #[28,2,0,0,0,3,6,3,4],
  #[44,1,1,0,0,0,3,6,10],
  #[39,0,0,1,0,1,6,6,10],
  #[30,0,1,0,2,1,6,6,10],
  #[27,0,0,0,1,3,6,4,6],
  #[41,0,0,2,0,0,4,6,10],
  #[33,1,1,0,1,1,6,6,10],
  #[30,1,0,0,0,3,6,3,4],
  #[46,0,1,0,0,0,3,5,8],
  #[39,0,0,0,2,0,5,6,10],
  #[32,1,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 15 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_31

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w17 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,3,6],
  #[1,1,3,0,0,0,3,2,2],
  #[0,6,0,0,0,0,2,2,2],
  #[8,2,0,0,0,0,2,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_17 : Valid 8 17 (by decide) w17 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w19 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,6],
  #[4,2,2,0,0,0,3,2,2],
  #[11,1,0,0,0,0,2,3,4],
  #[2,0,4,0,0,0,3,2,2],
  #[4,5,0,0,0,0,2,1,1],
  #[13,0,0,0,0,0,1,3,4],
  #[1,2,3,0,0,0,3,2,2],
  #[6,4,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 8 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w20 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,3,6],
  #[0,0,5,0,0,0,3,2,2],
  #[3,6,0,0,0,0,2,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[4,1,3,0,0,0,3,2,2],
  #[12,1,0,0,0,0,2,3,4],
  #[2,2,3,0,0,0,3,2,2],
  #[11,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 8 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w21 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,2,4],
  #[7,4,0,0,0,0,2,3,4],
  #[2,1,4,0,0,0,3,2,2],
  #[11,2,0,0,0,0,2,3,4],
  #[3,2,3,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,0,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 8 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w22 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,3,6],
  #[5,0,4,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,2,2],
  #[0,8,0,0,0,0,2,3,4],
  #[0,1,5,0,0,0,3,2,2],
  #[10,3,0,0,0,0,2,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 8 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w23 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,2],
  #[17,0,0,0,0,0,1,2,2],
  #[3,7,0,0,0,0,2,3,4],
  #[2,2,4,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[3,7,0,0,0,0,2,3,4],
  #[2,2,4,0,0,0,3,1,1],
  #[18,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_23 : Valid 8 23 (by decide) w23 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w24 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,4],
  #[0,9,0,0,0,0,2,3,4],
  #[4,0,5,0,0,0,3,1,1],
  #[18,0,0,0,0,0,1,2,2],
  #[6,6,0,0,0,0,2,3,4],
  #[6,0,4,0,0,0,3,3,4],
  #[1,0,6,0,0,0,3,2,2],
  #[17,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 8 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w25 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,8],
  #[4,2,0,3,0,0,4,2,2],
  #[17,1,0,0,0,0,2,2,2],
  #[7,6,0,0,0,0,2,3,4],
  #[6,2,3,0,0,0,3,3,4],
  #[3,1,5,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,2,2],
  #[10,5,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 8 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w26 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,2,4],
  #[8,6,0,0,0,0,2,2,2],
  #[0,10,0,0,0,0,2,3,4],
  #[4,2,4,0,0,0,3,3,4],
  #[3,0,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,2,2],
  #[12,4,0,0,0,0,2,2,2],
  #[5,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 8 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w27 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,6],
  #[3,0,6,0,0,0,3,3,4],
  #[1,0,7,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[15,3,0,0,0,0,2,2,2],
  #[9,6,0,0,0,0,2,2,2],
  #[3,9,0,0,0,0,2,3,4],
  #[10,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 8 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w28 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,3,6],
  #[19,0,1,0,0,0,3,3,4],
  #[15,2,1,0,0,0,3,3,4],
  #[14,1,2,0,0,0,3,3,4],
  #[13,0,3,0,0,0,3,3,4],
  #[9,2,3,0,0,0,3,3,4],
  #[8,1,4,0,0,0,3,3,4],
  #[8,0,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 8 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,8],
  #[10,1,1,2,0,0,4,3,4],
  #[4,2,5,0,0,0,3,3,4],
  #[5,0,6,0,0,0,3,3,4],
  #[3,1,6,0,0,0,3,3,4],
  #[1,2,6,0,0,0,3,3,4],
  #[2,0,7,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 8 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,1,2],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 8 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,2,4],
  #[7,10,0,0,0,0,2,2,2],
  #[15,6,0,0,0,0,2,2,2],
  #[23,2,0,0,0,0,2,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 8 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w34 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,3,6],
  #[0,2,8,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,3,4],
  #[11,1,5,0,0,0,3,2,2],
  #[6,11,0,0,0,0,2,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[26,1,0,0,0,0,2,1,1],
  #[28,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 8 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w38 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,3,6],
  #[9,1,7,0,0,0,3,2,2],
  #[8,12,0,0,0,0,2,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[1,2,9,0,0,0,3,3,4],
  #[12,1,6,0,0,0,3,2,2],
  #[14,9,0,0,0,0,2,1,1],
  #[32,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 8 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w41 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,4,8],
  #[8,0,1,6,0,0,4,3,4],
  #[9,1,8,0,0,0,3,2,2],
  #[13,11,0,0,0,0,2,1,1],
  #[34,0,0,0,0,0,1,3,4],
  #[7,2,8,0,0,0,3,2,2],
  #[11,12,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 8 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,3,6],
  #[16,1,6,0,0,0,3,2,2],
  #[27,4,0,0,0,0,2,3,4],
  #[6,0,10,0,0,0,3,2,2],
  #[6,15,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,3,4],
  #[8,2,8,0,0,0,3,2,2],
  #[14,11,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 8 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,4,8],
  #[11,2,0,6,0,0,4,2,2],
  #[1,19,0,0,0,0,2,1,1],
  #[38,0,0,0,0,0,1,3,4],
  #[13,1,8,0,0,0,3,2,2],
  #[26,6,0,0,0,0,2,3,4],
  #[7,1,10,0,0,0,3,2,2],
  #[15,12,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 8 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w48 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,4,8],
  #[31,1,0,2,0,0,4,3,4],
  #[4,1,12,0,0,0,3,4,6],
  #[29,2,0,2,0,0,4,3,4],
  #[2,2,12,0,0,0,3,4,6],
  #[30,0,1,2,0,0,4,3,4],
  #[3,0,13,0,0,0,3,4,6],
  #[29,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 8 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w51 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,6],
  #[8,2,11,0,0,0,3,2,2],
  #[28,8,0,0,0,0,2,3,4],
  #[13,1,10,0,0,0,3,2,2],
  #[36,4,0,0,0,0,2,3,4],
  #[18,0,9,0,0,0,3,1,1],
  #[44,0,0,0,0,0,1,3,4],
  #[20,2,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 8 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w56 : Array (Array ℕ) := #[#[74,0,0,0,0,0,1,2,4],
  #[41,4,0,0,0,0,2,2,2],
  #[0,25,0,0,0,0,2,1,1],
  #[49,0,0,0,0,0,1,2,2],
  #[7,21,0,0,0,0,2,3,4],
  #[8,0,14,0,0,0,3,2,2],
  #[33,8,0,0,0,0,2,3,4],
  #[19,2,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 8 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w59 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,4,8],
  #[32,0,0,5,0,0,4,3,4],
  #[1,2,16,0,0,0,3,4,6],
  #[44,0,0,2,0,0,4,4,6],
  #[28,2,0,5,0,0,4,3,4],
  #[0,1,17,0,0,0,3,4,6],
  #[40,2,0,2,0,0,4,3,4],
  #[18,1,11,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 8 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w64 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,4,8],
  #[15,2,1,9,0,0,4,4,6],
  #[45,2,0,2,0,0,4,4,6],
  #[33,2,0,5,0,0,4,3,4],
  #[6,2,16,0,0,0,3,3,4],
  #[50,2,1,0,0,0,3,4,6],
  #[38,2,1,3,0,0,4,4,6],
  #[27,2,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_64 : Valid 8 64 (by decide) w64 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w69 : Array (Array ℕ) := #[#[93,0,0,0,0,0,1,4,8],
  #[46,0,0,4,0,0,4,4,6],
  #[33,1,1,6,0,0,4,3,4],
  #[5,2,18,0,0,0,3,3,4],
  #[57,1,1,0,0,0,3,4,6],
  #[46,2,0,3,0,0,4,4,6],
  #[38,0,0,6,0,0,4,4,6],
  #[26,1,1,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 8 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w76 : Array (Array ℕ) := #[#[103,0,0,0,0,0,1,3,6],
  #[12,0,19,0,0,0,3,4,6],
  #[22,0,0,12,0,0,4,2,2],
  #[49,10,0,0,0,0,2,2,2],
  #[23,23,0,0,0,0,2,3,4],
  #[33,0,12,0,0,0,3,3,4],
  #[19,1,16,0,0,0,3,3,4],
  #[6,2,20,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_76 : Valid 8 76 (by decide) w76 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w85 : Array (Array ℕ) := #[#[117,0,0,0,0,0,1,4,8],
  #[66,2,0,2,0,0,4,4,6],
  #[59,2,1,3,0,0,4,4,6],
  #[54,2,0,5,0,0,4,4,6],
  #[47,2,1,6,0,0,4,4,6],
  #[42,2,0,8,0,0,4,4,6],
  #[35,2,1,9,0,0,4,4,6],
  #[31,2,0,11,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_85 : Valid 8 85 (by decide) w85 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w94 : Array (Array ℕ) := #[#[130,0,0,0,0,0,1,4,8],
  #[51,0,0,9,0,0,4,4,6],
  #[44,2,1,9,0,0,4,4,6],
  #[42,1,1,10,0,0,4,4,6],
  #[40,0,1,11,0,0,4,4,6],
  #[35,2,0,12,0,0,4,4,6],
  #[33,1,0,13,0,0,4,4,6],
  #[32,0,0,14,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 8 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w105 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,1,2],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_105 : Valid 8 105 (by decide) w105 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w120 : Array (Array ℕ) := #[#[169,0,0,0,0,0,1,4,8],
  #[79,1,0,8,0,0,4,4,6],
  #[85,0,0,7,0,0,4,4,6],
  #[86,2,1,5,0,0,4,4,6],
  #[92,1,1,4,0,0,4,4,6],
  #[98,0,1,3,0,0,4,4,6],
  #[101,2,0,2,0,0,4,4,6],
  #[107,1,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 8 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w141 : Array (Array ℕ) := #[#[200,0,0,0,0,0,1,4,8],
  #[56,1,0,19,0,0,4,4,6],
  #[66,2,0,16,0,0,4,4,6],
  #[79,0,1,13,0,0,4,4,6],
  #[89,1,1,10,0,0,4,4,6],
  #[99,2,1,7,0,0,4,4,6],
  #[114,0,0,5,0,0,4,4,6],
  #[124,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_141 : Valid 8 141 (by decide) w141 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w168 : Array (Array ℕ) := #[#[241,0,0,0,0,0,1,4,8],
  #[134,0,1,6,0,0,4,4,6],
  #[153,0,1,1,0,0,4,4,6],
  #[61,2,0,24,0,0,4,4,6],
  #[81,2,0,19,0,0,4,4,6],
  #[101,2,0,14,0,0,4,4,6],
  #[121,2,0,9,0,0,4,4,6],
  #[141,2,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_168 : Valid 8 168 (by decide) w168 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w205 : Array (Array ℕ) := #[#[296,0,0,0,0,0,1,4,8],
  #[110,0,0,22,0,0,4,4,6],
  #[142,0,0,14,0,0,4,4,6],
  #[173,0,0,6,0,0,4,4,6],
  #[70,0,0,32,0,0,4,4,6],
  #[102,0,0,24,0,0,4,4,6],
  #[134,0,0,16,0,0,4,4,6],
  #[166,0,0,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_205 : Valid 8 205 (by decide) w205 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w266 : Array (Array ℕ) := #[#[388,0,0,0,0,0,1,5,10],
  #[249,0,0,1,1,0,5,4,6],
  #[120,2,1,33,0,0,4,4,6],
  #[172,2,1,20,0,0,4,4,6],
  #[223,2,1,7,0,0,4,4,6],
  #[103,0,0,39,0,0,4,4,6],
  #[155,0,0,26,0,0,4,4,6],
  #[207,0,0,13,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_266 : Valid 8 266 (by decide) w266 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w375 : Array (Array ℕ) := #[#[551,0,0,0,0,0,1,4,8],
  #[248,2,0,29,0,0,4,4,6],
  #[335,2,0,7,0,0,4,4,6],
  #[175,1,1,47,0,0,4,4,6],
  #[263,1,1,25,0,0,4,4,6],
  #[350,1,1,3,0,0,4,4,6],
  #[192,0,0,44,0,0,4,4,6],
  #[280,0,0,22,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_375 : Valid 8 375 (by decide) w375 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w630 : Array (Array ℕ) := #[#[933,0,0,0,0,0,1,4,8],
  #[252,0,1,92,0,0,4,4,6],
  #[423,2,0,49,0,0,4,4,6],
  #[596,1,0,6,0,0,4,4,6],
  #[348,2,1,67,0,0,4,4,6],
  #[521,1,1,24,0,0,4,4,6],
  #[275,2,0,86,0,0,4,4,6],
  #[449,1,0,43,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_630 : Valid 8 630 (by decide) w630 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1905 : Array (Array ℕ) := #[#[2846,0,0,0,0,0,1,5,10],
  #[1617,0,0,0,56,0,5,4,6],
  #[850,2,0,261,0,0,4,4,6],
  #[1449,0,0,112,0,0,4,4,6],
  #[778,0,0,280,0,0,4,4,6],
  #[1372,1,1,130,0,0,4,4,6],
  #[701,1,1,298,0,0,4,4,6],
  #[1298,2,0,149,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1905 : Valid 8 1905 (by decide) w1905 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_17

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

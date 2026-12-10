import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w16 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,2],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_16 : Valid 7 16 (by decide) w16 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w18 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,6],
  #[0,1,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[7,3,0,0,0,0,2,2,2],
  #[2,6,0,0,0,0,2,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[8,3,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_18 : Valid 7 18 (by decide) w18 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w19 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,4],
  #[8,3,0,0,0,0,2,2,2],
  #[4,5,0,0,0,0,2,2,2],
  #[0,7,0,0,0,0,2,3,4],
  #[6,0,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,2,2],
  #[11,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 7 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w20 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,3,6],
  #[3,2,3,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,2,2],
  #[13,1,0,0,0,0,2,2,2],
  #[11,2,0,0,0,0,2,2,2],
  #[9,3,0,0,0,0,2,2,2],
  #[8,4,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 7 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w21 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,1,2],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 7 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w22 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[8,0,3,0,0,0,3,3,4],
  #[7,2,2,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,3,4],
  #[11,0,2,0,0,0,3,3,4],
  #[10,2,1,0,0,0,3,3,4],
  #[13,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 7 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w23 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,1,2],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_23 : Valid 7 23 (by decide) w23 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w24 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,2,4],
  #[5,7,0,0,0,0,2,2,2],
  #[11,4,0,0,0,0,2,2,2],
  #[17,1,0,0,0,0,2,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 7 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w25 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,6],
  #[2,0,6,0,0,0,3,3,4],
  #[4,2,4,0,0,0,3,2,2],
  #[0,10,0,0,0,0,2,2,2],
  #[8,6,0,0,0,0,2,2,2],
  #[16,2,0,0,0,0,2,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 7 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w29 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,3,6],
  #[9,0,5,0,0,0,3,2,2],
  #[12,6,0,0,0,0,2,1,1],
  #[23,0,0,0,0,0,1,3,4],
  #[4,1,6,0,0,0,3,2,2],
  #[4,10,0,0,0,0,2,2,2],
  #[22,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 7 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w30 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,1,2],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[7,9,0,0,0,0,2,1,1],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[7,9,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 7 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w33 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,2,4],
  #[6,11,0,0,0,0,2,1,1],
  #[27,0,0,0,0,0,1,3,4],
  #[10,0,6,0,0,0,3,2,2],
  #[19,4,0,0,0,0,2,3,4],
  #[5,1,7,0,0,0,3,2,2],
  #[12,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 7 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w36 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,3,6],
  #[3,2,8,0,0,0,3,3,4],
  #[20,2,2,0,0,0,3,3,4],
  #[5,1,8,0,0,0,3,3,4],
  #[22,1,2,0,0,0,3,3,4],
  #[7,0,8,0,0,0,3,3,4],
  #[25,0,2,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 7 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w39 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,2,4],
  #[23,5,0,0,0,0,2,3,4],
  #[13,0,7,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,2,2],
  #[1,16,0,0,0,0,2,3,4],
  #[0,2,10,0,0,0,3,2,2],
  #[14,10,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 7 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w42 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,3,6],
  #[12,2,7,0,0,0,3,1,1],
  #[36,0,0,0,0,0,1,2,2],
  #[6,15,0,0,0,0,2,3,4],
  #[7,0,10,0,0,0,3,2,2],
  #[28,4,0,0,0,0,2,3,4],
  #[17,1,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 7 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w45 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,1,2],
  #[39,0,0,0,0,0,1,2,2],
  #[11,14,0,0,0,0,2,3,4],
  #[11,1,9,0,0,0,3,1,1],
  #[39,0,0,0,0,0,1,2,2],
  #[11,14,0,0,0,0,2,3,4],
  #[11,1,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 7 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w50 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,6],
  #[26,0,6,0,0,0,3,3,4],
  #[14,0,10,0,0,0,3,3,4],
  #[3,0,14,0,0,0,3,3,4],
  #[37,2,1,0,0,0,3,3,4],
  #[25,2,5,0,0,0,3,3,4],
  #[14,2,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 7 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w55 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,3,6],
  #[8,0,14,0,0,0,3,1,1],
  #[49,0,0,0,0,0,1,2,2],
  #[29,10,0,0,0,0,2,2,2],
  #[9,20,0,0,0,0,2,3,4],
  #[19,0,10,0,0,0,3,3,4],
  #[9,1,13,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 7 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w62 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,4,8],
  #[45,2,1,1,0,0,4,3,4],
  #[38,0,6,0,0,0,3,3,4],
  #[30,1,8,0,0,0,3,3,4],
  #[22,2,10,0,0,0,3,3,4],
  #[17,0,13,0,0,0,3,3,4],
  #[10,1,15,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 7 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w69 : Array (Array ℕ) := #[#[94,0,0,0,0,0,1,3,6],
  #[22,1,13,0,0,0,3,3,4],
  #[17,2,14,0,0,0,3,3,4],
  #[15,0,16,0,0,0,3,3,4],
  #[10,1,17,0,0,0,3,3,4],
  #[5,2,18,0,0,0,3,3,4],
  #[4,0,20,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 7 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w78 : Array (Array ℕ) := #[#[108,0,0,0,0,0,1,1,2],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_78 : Valid 7 78 (by decide) w78 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w91 : Array (Array ℕ) := #[#[127,0,0,0,0,0,1,4,8],
  #[61,0,0,6,0,0,4,3,4],
  #[55,0,10,0,0,0,3,3,4],
  #[61,0,8,0,0,0,3,3,4],
  #[67,0,6,0,0,0,3,3,4],
  #[73,0,4,0,0,0,3,3,4],
  #[79,0,2,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_91 : Valid 7 91 (by decide) w91 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w110 : Array (Array ℕ) := #[#[155,0,0,0,0,0,1,3,6],
  #[17,0,29,0,0,0,3,3,4],
  #[32,0,24,0,0,0,3,3,4],
  #[47,0,19,0,0,0,3,3,4],
  #[62,0,14,0,0,0,3,3,4],
  #[77,0,9,0,0,0,3,3,4],
  #[92,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_110 : Valid 7 110 (by decide) w110 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w135 : Array (Array ℕ) := #[#[193,0,0,0,0,0,1,2,4],
  #[75,27,0,0,0,0,2,1,1],
  #[128,0,0,0,0,0,1,3,4],
  #[20,2,35,0,0,0,3,3,4],
  #[47,2,26,0,0,0,3,2,2],
  #[23,53,0,0,0,0,2,2,2],
  #[77,26,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_135 : Valid 7 135 (by decide) w135 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w176 : Array (Array ℕ) := #[#[254,0,0,0,0,0,1,3,6],
  #[65,0,35,0,0,0,3,3,4],
  #[111,1,19,0,0,0,3,4,6],
  #[158,2,1,1,0,0,4,3,4],
  #[30,1,46,0,0,0,3,3,4],
  #[76,2,30,0,0,0,3,4,6],
  #[139,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_176 : Valid 7 176 (by decide) w176 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w247 : Array (Array ℕ) := #[#[361,0,0,0,0,0,1,1,2],
  #[240,0,0,0,0,0,1,3,4],
  #[75,2,54,0,0,0,3,4,6],
  #[184,1,1,13,0,0,4,1,1],
  #[240,0,0,0,0,0,1,3,4],
  #[75,2,54,0,0,0,3,4,6],
  #[184,1,1,13,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_247 : Valid 7 247 (by decide) w247 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w416 : Array (Array ℕ) := #[#[614,0,0,0,0,0,1,4,8],
  #[297,1,1,27,0,0,4,1,1],
  #[409,0,0,0,0,0,1,3,4],
  #[161,0,83,0,0,0,3,4,6],
  #[350,2,1,13,0,0,4,3,4],
  #[76,2,110,0,0,0,3,4,6],
  #[297,1,1,27,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_416 : Valid 7 416 (by decide) w416 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

def w1261 : Array (Array ℕ) := #[#[1881,0,0,0,0,0,1,3,6],
  #[247,0,336,0,0,0,3,4,6],
  #[974,0,0,70,0,0,4,3,4],
  #[163,0,364,0,0,0,3,4,6],
  #[918,0,0,84,0,0,4,3,4],
  #[79,0,392,0,0,0,3,4,6],
  #[863,0,0,98,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1261 : Valid 7 1261 (by decide) w1261 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

#print axioms valid_16

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

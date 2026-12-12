import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w43 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,12],
  #[18,1,0,0,1,1,6,6,10],
  #[15,1,1,0,1,1,6,6,10],
  #[15,2,0,0,0,2,6,6,10],
  #[15,0,0,0,2,1,6,6,10],
  #[12,0,1,0,2,1,6,6,10],
  #[13,1,0,0,1,2,6,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[24,2,1,0,0,0,3,4,6],
  #[23,2,0,1,0,0,4,5,8],
  #[24,1,0,0,1,0,5,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[21,2,0,0,0,1,6,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[18,0,1,0,2,0,5,6,10],
  #[18,1,0,0,1,1,6,6,10],
  #[16,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 17 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,1,2],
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
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 17 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[25,1,0,0,0,1,6,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[25,2,0,1,0,0,4,3,4],
  #[28,1,1,0,0,0,3,1,1],
  #[32,0,0,0,0,0,1,6,10],
  #[16,0,0,0,1,2,6,6,10],
  #[17,0,0,1,0,2,6,6,10],
  #[17,2,0,0,0,2,6,6,10],
  #[19,0,1,0,1,1,6,6,10],
  #[20,0,1,1,0,1,6,5,8],
  #[23,0,0,0,2,0,5,6,10],
  #[25,1,0,0,0,1,6,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[25,2,0,1,0,0,4,3,4],
  #[28,1,1,0,0,0,3,1,1],
  #[34,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 17 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w46 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[18,0,0,0,2,1,6,6,10],
  #[20,0,1,0,1,1,6,6,10],
  #[24,0,0,1,0,1,6,5,8],
  #[24,1,1,0,1,0,5,4,6],
  #[27,1,0,1,0,0,4,6,10],
  #[16,0,0,0,0,3,6,6,10],
  #[15,0,1,0,2,1,6,6,10],
  #[20,1,0,0,0,2,6,6,10],
  #[21,0,1,1,0,1,6,6,10],
  #[24,2,0,0,0,1,6,5,8],
  #[29,0,0,0,1,0,5,3,4],
  #[30,0,1,0,0,0,3,6,10],
  #[15,1,0,0,1,2,6,6,10],
  #[17,1,1,0,0,2,6,6,10],
  #[20,0,0,2,0,1,6,5,8],
  #[25,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 17 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

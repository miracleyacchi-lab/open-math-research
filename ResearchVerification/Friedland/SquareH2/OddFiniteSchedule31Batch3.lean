import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

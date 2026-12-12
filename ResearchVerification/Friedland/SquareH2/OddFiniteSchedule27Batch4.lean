import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w43 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[15,1,0,0,1,2,6,4,6],
  #[25,0,0,2,0,0,4,5,8],
  #[17,0,1,2,1,0,5,5,8],
  #[12,0,0,3,2,0,5,4,6],
  #[26,0,1,1,0,0,4,5,8],
  #[20,0,0,2,1,0,5,5,8],
  #[13,0,1,2,2,0,5,4,6],
  #[29,0,0,1,0,0,4,5,8],
  #[21,0,1,1,1,0,5,5,8],
  #[16,0,0,2,2,0,5,3,4],
  #[30,0,1,0,0,0,3,5,8],
  #[25,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 13 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[24,2,0,0,0,1,6,5,8],
  #[17,0,0,3,1,0,5,5,8],
  #[13,0,1,1,3,0,5,4,6],
  #[28,1,0,1,0,0,4,4,6],
  #[22,0,0,3,0,0,4,5,8],
  #[17,0,1,1,2,0,5,5,8],
  #[15,0,0,0,4,0,5,4,6],
  #[26,2,0,1,0,0,4,5,8],
  #[22,0,1,1,1,0,5,5,8],
  #[19,0,0,0,3,0,5,5,8],
  #[13,1,0,0,4,0,5,4,6],
  #[28,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 13 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,6,12],
  #[20,0,0,1,0,2,6,2,2],
  #[33,1,0,0,0,0,2,5,8],
  #[30,0,0,0,1,0,5,5,8],
  #[23,0,1,1,1,0,5,5,8],
  #[18,0,0,3,1,0,5,5,8],
  #[15,1,0,1,3,0,5,2,2],
  #[31,2,0,0,0,0,2,5,8],
  #[28,1,0,0,1,0,5,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[18,0,1,1,2,0,5,5,8],
  #[14,0,0,3,2,0,5,3,4],
  #[33,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 13 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w46 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,5,10],
  #[29,1,0,0,1,0,5,4,6],
  #[24,0,0,3,0,0,4,5,8],
  #[20,0,1,2,1,0,5,5,8],
  #[18,0,0,2,2,0,5,5,8],
  #[15,0,1,1,3,0,5,2,2],
  #[34,1,0,0,0,0,2,4,6],
  #[28,2,0,1,0,0,4,4,6],
  #[25,0,1,2,0,0,4,5,8],
  #[23,0,0,2,1,0,5,5,8],
  #[19,0,1,1,2,0,5,5,8],
  #[17,0,0,1,3,0,5,5,8],
  #[15,0,1,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 13 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

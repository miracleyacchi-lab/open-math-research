import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

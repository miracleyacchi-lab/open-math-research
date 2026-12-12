import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

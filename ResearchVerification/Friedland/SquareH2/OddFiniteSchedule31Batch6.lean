import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

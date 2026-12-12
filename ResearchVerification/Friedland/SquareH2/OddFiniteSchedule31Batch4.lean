import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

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
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w47 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,4,8],
  #[26,2,0,1,0,0,4,6,10],
  #[13,1,1,0,1,2,6,6,10],
  #[18,1,1,0,0,2,6,6,10],
  #[22,0,1,1,0,1,6,5,8],
  #[25,1,1,0,1,0,5,3,4],
  #[29,1,1,0,0,0,3,6,10],
  #[18,0,0,0,1,2,6,6,10],
  #[23,0,0,0,0,2,6,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[30,0,0,0,1,0,5,1,1],
  #[34,0,0,0,0,0,1,6,10],
  #[19,0,0,1,0,2,6,6,10],
  #[22,1,0,0,1,1,6,6,10],
  #[27,1,0,0,0,1,6,4,6],
  #[30,0,0,1,0,0,4,6,10],
  #[16,0,0,2,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 17 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,12],
  #[23,1,0,0,1,1,6,4,6],
  #[27,0,0,2,0,0,4,6,10],
  #[18,0,0,0,0,3,6,6,10],
  #[22,1,0,0,0,2,6,6,10],
  #[26,2,0,0,0,1,6,3,4],
  #[32,0,1,0,0,0,3,6,10],
  #[20,0,0,1,0,2,6,6,10],
  #[24,1,0,1,0,1,6,4,6],
  #[27,2,0,1,0,0,4,6,10],
  #[17,1,0,0,1,2,6,6,10],
  #[22,0,0,2,0,1,6,5,8],
  #[27,0,1,0,1,0,5,6,10],
  #[16,1,0,0,0,3,6,6,10],
  #[20,2,0,0,0,2,6,6,10],
  #[27,0,1,0,0,1,6,3,4],
  #[32,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 17 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w49 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,12],
  #[15,2,0,0,0,3,6,6,10],
  #[25,0,0,0,0,2,6,5,8],
  #[28,0,1,0,1,0,5,6,10],
  #[15,1,1,0,1,2,6,6,10],
  #[23,0,0,2,0,1,6,5,8],
  #[31,0,0,0,1,0,5,6,10],
  #[18,1,0,0,1,2,6,6,10],
  #[24,0,1,1,0,1,6,4,6],
  #[30,1,0,1,0,0,4,6,10],
  #[18,0,1,0,2,1,6,6,10],
  #[27,0,0,1,0,1,6,3,4],
  #[31,1,1,0,0,0,3,6,10],
  #[21,0,0,0,2,1,6,6,10],
  #[28,0,1,0,0,1,6,2,2],
  #[34,1,0,0,0,0,2,6,10],
  #[22,2,0,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 17 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w50 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,12],
  #[26,1,1,0,0,1,6,6,10],
  #[17,0,1,0,0,3,6,6,10],
  #[24,0,1,0,1,1,6,4,6],
  #[29,2,0,1,0,0,4,6,10],
  #[20,1,0,1,0,2,6,6,10],
  #[27,2,0,0,0,1,6,6,10],
  #[18,1,0,0,0,3,6,6,10],
  #[25,1,0,0,1,1,6,4,6],
  #[33,0,0,1,0,0,4,6,10],
  #[22,0,0,0,2,1,6,6,10],
  #[31,0,0,0,0,1,6,6,10],
  #[16,1,1,0,1,2,6,6,10],
  #[25,0,1,1,0,1,6,3,4],
  #[32,1,1,0,0,0,3,6,10],
  #[23,0,1,0,0,2,6,5,8],
  #[30,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 17 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

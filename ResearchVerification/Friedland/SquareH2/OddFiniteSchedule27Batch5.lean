import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w47 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,6,12],
  #[23,1,0,0,0,2,6,5,8],
  #[18,0,0,1,3,0,5,5,8],
  #[15,1,0,0,4,0,5,5,8],
  #[14,0,0,1,4,0,5,3,4],
  #[30,2,1,0,0,0,3,5,8],
  #[32,0,0,0,1,0,5,4,6],
  #[26,0,1,2,0,0,4,5,8],
  #[27,0,0,0,2,0,5,5,8],
  #[21,0,1,2,1,0,5,5,8],
  #[22,0,0,0,3,0,5,5,8],
  #[16,0,1,2,2,0,5,5,8],
  #[19,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 13 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,3,6],
  #[31,2,1,0,0,0,3,4,6],
  #[30,2,0,1,0,0,4,5,8],
  #[31,1,0,0,1,0,5,5,8],
  #[28,1,1,0,1,0,5,5,8],
  #[27,1,0,1,1,0,5,5,8],
  #[28,0,0,0,2,0,5,5,8],
  #[25,0,1,0,2,0,5,5,8],
  #[24,0,0,1,2,0,5,5,8],
  #[21,0,1,1,2,0,5,5,8],
  #[20,0,0,2,2,0,5,5,8],
  #[17,0,1,2,2,0,5,5,8],
  #[18,0,0,3,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 13 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w49 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,6,12],
  #[26,1,0,0,1,1,6,5,8],
  #[23,1,0,1,2,0,5,5,8],
  #[22,0,0,3,1,0,5,5,8],
  #[22,0,1,1,2,0,5,5,8],
  #[24,0,0,0,3,0,5,5,8],
  #[22,1,0,0,3,0,5,5,8],
  #[21,0,0,2,2,0,5,5,8],
  #[21,0,1,0,3,0,5,5,8],
  #[19,1,1,0,3,0,5,5,8],
  #[18,0,1,2,2,0,5,5,8],
  #[20,0,0,1,3,0,5,5,8],
  #[20,1,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 13 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w50 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,1,2],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1],
  #[40,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 13 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

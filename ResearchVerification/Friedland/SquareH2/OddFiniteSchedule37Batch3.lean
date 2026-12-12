import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w49 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,4,8],
  #[28,2,0,1,0,0,4,5,8],
  #[28,0,1,0,1,0,5,6,10],
  #[27,0,1,0,0,1,6,5,8],
  #[23,0,1,0,2,0,5,6,10],
  #[22,0,1,0,1,1,6,6,10],
  #[21,0,1,0,0,2,6,6,10],
  #[17,0,1,0,2,1,6,6,10],
  #[16,0,1,0,1,2,6,6,10],
  #[16,0,1,0,0,3,6,3,4],
  #[29,2,1,0,0,0,3,5,8],
  #[31,0,0,0,1,0,5,6,10],
  #[30,0,0,0,0,1,6,5,8],
  #[26,0,0,0,2,0,5,6,10],
  #[25,0,0,0,1,1,6,6,10],
  #[24,0,0,0,0,2,6,6,10],
  #[20,0,0,0,2,1,6,6,10],
  #[20,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 18 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w50 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,6,12],
  #[24,1,0,0,1,1,6,6,10],
  #[23,0,0,2,0,1,6,6,10],
  #[23,0,1,0,1,1,6,6,10],
  #[21,1,1,0,1,1,6,6,10],
  #[25,0,0,0,0,2,6,6,10],
  #[23,1,0,0,0,2,6,6,10],
  #[21,2,0,0,0,2,6,6,10],
  #[22,0,1,0,0,2,6,6,10],
  #[20,1,1,0,0,2,6,6,10],
  #[21,0,0,0,2,1,6,6,10],
  #[21,0,0,1,0,2,6,6,10],
  #[19,1,0,1,0,2,6,6,10],
  #[18,0,1,0,2,1,6,6,10],
  #[18,0,1,1,0,2,6,6,10],
  #[20,0,0,0,1,2,6,6,10],
  #[18,1,0,0,1,2,6,6,10],
  #[19,0,0,2,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 18 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w51 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,6,12],
  #[16,2,0,0,0,3,6,6,10],
  #[20,0,0,0,0,3,6,6,10],
  #[18,0,1,0,1,2,6,6,10],
  #[19,1,0,0,1,2,6,6,10],
  #[19,0,1,1,0,2,6,6,10],
  #[20,1,0,1,0,2,6,6,10],
  #[22,0,0,0,2,1,6,6,10],
  #[23,0,1,0,0,2,6,6,10],
  #[24,1,0,0,0,2,6,6,10],
  #[22,1,1,0,1,1,6,6,10],
  #[24,0,0,2,0,1,6,6,10],
  #[27,0,0,0,1,1,6,5,8],
  #[25,0,1,0,2,0,5,6,10],
  #[28,0,0,1,0,1,6,6,10],
  #[27,1,1,0,0,1,6,6,10],
  #[28,2,0,0,0,1,6,6,10],
  #[33,0,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 18 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,6,12],
  #[30,0,1,0,0,1,6,5,8],
  #[31,0,1,0,1,0,5,4,6],
  #[31,2,0,1,0,0,4,3,4],
  #[35,0,1,0,0,0,3,6,10],
  #[16,1,1,0,0,3,6,6,10],
  #[17,1,1,0,1,2,6,6,10],
  #[20,0,1,1,0,2,6,6,10],
  #[22,1,1,0,0,2,6,6,10],
  #[23,1,1,0,1,1,6,6,10],
  #[26,0,1,1,0,1,6,6,10],
  #[28,1,1,0,0,1,6,5,8],
  #[29,1,1,0,1,0,5,4,6],
  #[32,0,1,1,0,0,4,3,4],
  #[33,1,1,0,0,0,3,6,10],
  #[17,0,0,0,2,2,6,6,10],
  #[21,0,0,0,0,3,6,6,10],
  #[23,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 18 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

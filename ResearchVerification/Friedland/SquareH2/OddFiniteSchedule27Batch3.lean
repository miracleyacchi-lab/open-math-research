import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w39 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,5,10],
  #[22,1,0,0,1,0,5,5,8],
  #[13,1,0,0,3,0,5,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[12,0,1,0,3,0,5,4,6],
  #[18,0,1,2,0,0,4,5,8],
  #[9,0,1,2,2,0,5,5,8],
  #[18,1,0,1,1,0,5,5,8],
  #[9,1,0,1,3,0,5,5,8],
  #[18,0,1,1,1,0,5,2,2],
  #[27,1,0,0,0,0,2,5,8],
  #[18,1,0,0,2,0,5,3,4],
  #[27,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 13 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,12],
  #[17,0,0,2,0,1,6,4,6],
  #[26,0,0,1,0,0,4,5,8],
  #[16,1,1,0,2,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[19,1,0,0,2,0,5,1,1],
  #[30,0,0,0,0,0,1,4,6],
  #[18,0,0,3,0,0,4,5,8],
  #[12,0,0,1,3,0,5,4,6],
  #[19,0,1,2,0,0,4,5,8],
  #[13,0,1,0,3,0,5,4,6],
  #[22,0,0,2,0,0,4,5,8],
  #[17,0,0,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 13 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w41 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,3,6],
  #[26,1,1,0,0,0,3,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[13,0,0,1,3,0,5,4,6],
  #[23,0,0,2,0,0,4,5,8],
  #[15,0,0,3,1,0,5,3,4],
  #[26,1,1,0,0,0,3,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[13,0,0,1,3,0,5,4,6],
  #[23,0,0,2,0,0,4,5,8],
  #[15,0,0,3,1,0,5,3,4],
  #[26,1,1,0,0,0,3,5,8],
  #[23,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 13 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,5,10],
  #[19,0,1,0,2,0,5,5,8],
  #[11,0,0,3,2,0,5,4,6],
  #[24,0,0,2,0,0,4,5,8],
  #[17,1,0,1,2,0,5,2,2],
  #[30,1,0,0,0,0,2,5,8],
  #[23,0,0,1,1,0,5,5,8],
  #[16,1,0,0,3,0,5,3,4],
  #[25,2,1,0,0,0,3,5,8],
  #[22,0,0,0,2,0,5,5,8],
  #[12,0,1,2,2,0,5,4,6],
  #[25,0,1,1,0,0,4,5,8],
  #[18,1,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 13 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

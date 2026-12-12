import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w41 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,12],
  #[19,0,0,0,1,1,6,6,10],
  #[24,0,0,0,0,1,6,3,4],
  #[22,2,1,0,0,0,3,5,8],
  #[9,0,1,2,2,0,5,6,10],
  #[19,0,0,0,1,1,6,6,10],
  #[24,0,0,0,0,1,6,3,4],
  #[22,2,1,0,0,0,3,5,8],
  #[9,0,1,2,2,0,5,6,10],
  #[19,0,0,0,1,1,6,6,10],
  #[24,0,0,0,0,1,6,3,4],
  #[22,2,1,0,0,0,3,5,8],
  #[9,0,1,2,2,0,5,6,10],
  #[19,0,0,0,1,1,6,6,10],
  #[24,0,0,0,0,1,6,3,4],
  #[23,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 16 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,12],
  #[12,1,0,0,1,2,6,6,10],
  #[17,0,0,2,0,1,6,5,8],
  #[22,0,1,0,1,0,5,5,8],
  #[11,0,0,0,4,0,5,6,10],
  #[18,1,0,0,1,1,6,4,6],
  #[22,0,0,2,0,0,4,5,8],
  #[9,0,1,1,3,0,5,6,10],
  #[20,0,0,0,1,1,6,5,8],
  #[23,1,0,0,1,0,5,5,8],
  #[9,0,0,3,2,0,5,6,10],
  #[18,0,1,1,0,1,6,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[10,1,0,1,3,0,5,5,8],
  #[18,0,1,0,2,0,5,4,6],
  #[25,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 16 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w43 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,6,12],
  #[21,2,0,0,0,1,6,5,8],
  #[9,0,0,2,3,0,5,6,10],
  #[21,0,0,0,1,1,6,4,6],
  #[23,2,0,1,0,0,4,6,10],
  #[17,0,1,0,0,2,6,6,10],
  #[23,1,0,0,0,1,6,5,8],
  #[10,1,0,0,4,0,5,6,10],
  #[19,0,1,1,0,1,6,4,6],
  #[25,1,0,1,0,0,4,6,10],
  #[16,2,0,0,0,2,6,6,10],
  #[25,0,0,0,0,1,6,5,8],
  #[12,0,0,0,4,0,5,5,8],
  #[19,0,1,0,2,0,5,4,6],
  #[27,0,0,1,0,0,4,6,10],
  #[19,1,0,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 16 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[17,0,0,0,2,1,6,6,10],
  #[26,0,0,0,0,1,6,6,10],
  #[14,0,1,0,2,1,6,6,10],
  #[23,0,1,0,0,1,6,6,10],
  #[14,1,0,0,1,2,6,6,10],
  #[23,0,0,1,0,1,6,2,2],
  #[30,1,0,0,0,0,2,6,10],
  #[20,0,1,1,0,1,6,3,4],
  #[27,1,1,0,0,0,3,6,10],
  #[19,0,0,2,0,1,6,4,6],
  #[26,1,0,1,0,0,4,6,10],
  #[21,0,0,0,0,2,6,5,8],
  #[27,0,0,0,1,0,5,6,10],
  #[18,0,1,0,0,2,6,5,8],
  #[25,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 16 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

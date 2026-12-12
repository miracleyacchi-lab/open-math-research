import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w41 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,1,2],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[32,0,0,0,0,0,1,1,1],
  #[33,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 12 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[24,0,1,0,0,1,6,5,8],
  #[24,0,0,1,1,0,5,5,8],
  #[23,1,1,0,1,0,5,4,6],
  #[25,0,0,2,0,0,4,5,8],
  #[28,0,0,0,1,0,5,4,6],
  #[25,2,0,1,0,0,4,4,6],
  #[29,0,0,1,0,0,4,3,4],
  #[28,1,1,0,0,0,3,2,2],
  #[28,2,0,0,0,0,2,4,6],
  #[2,2,1,6,0,0,4,4,6],
  #[8,0,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 12 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w43 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[18,0,0,1,0,2,6,5,8],
  #[16,0,0,2,2,0,5,5,8],
  #[17,0,0,3,1,0,5,5,8],
  #[19,1,1,0,2,0,5,5,8],
  #[24,0,0,0,2,0,5,5,8],
  #[25,0,0,1,1,0,5,4,6],
  #[26,0,0,2,0,0,4,4,6],
  #[26,2,0,1,0,0,4,3,4],
  #[29,1,1,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,4,6],
  #[8,2,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 12 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,10],
  #[27,0,1,0,1,0,5,4,6],
  #[29,1,0,1,0,0,4,2,2],
  #[32,1,0,0,0,0,2,4,6],
  #[7,2,0,6,0,0,4,5,8],
  #[17,0,0,2,2,0,5,5,8],
  #[21,0,0,1,2,0,5,5,8],
  #[25,0,0,0,2,0,5,5,8],
  #[25,1,1,0,1,0,5,4,6],
  #[27,2,0,1,0,0,4,2,2],
  #[30,2,0,0,0,0,2,4,6],
  #[10,0,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 12 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

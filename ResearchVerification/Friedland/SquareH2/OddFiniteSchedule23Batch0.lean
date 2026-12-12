import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w25 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,2,4],
  #[0,9,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,2,2],
  #[9,4,0,0,0,0,2,3,4],
  #[0,0,6,0,0,0,3,2,2],
  #[2,8,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[2,2,4,0,0,0,3,2,2],
  #[9,4,0,0,0,0,2,3,4],
  #[1,0,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 11 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w27 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,6],
  #[14,1,1,0,0,0,3,4,6],
  #[8,0,1,2,0,0,4,4,6],
  #[0,2,0,4,0,0,4,4,6],
  #[8,2,1,1,0,0,4,4,6],
  #[3,1,1,3,0,0,4,4,6],
  #[13,1,0,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,3,4],
  #[16,0,1,0,0,0,3,4,6],
  #[7,2,0,2,0,0,4,4,6],
  #[3,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 11 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w28 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,10],
  #[10,1,1,0,1,0,5,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[8,2,0,2,0,0,4,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[8,2,0,2,0,0,4,4,6],
  #[2,2,1,3,0,0,4,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[10,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 11 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,6,12],
  #[9,1,0,0,1,1,6,4,6],
  #[17,0,0,1,0,0,4,4,6],
  #[9,2,0,2,0,0,4,4,6],
  #[5,1,1,3,0,0,4,2,2],
  #[17,2,0,0,0,0,2,4,6],
  #[12,1,1,1,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[2,2,0,4,0,0,4,4,6],
  #[17,0,0,1,0,0,4,4,6],
  #[10,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 11 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

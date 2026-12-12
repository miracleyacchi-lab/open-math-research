import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w27 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,6,12],
  #[9,2,0,0,0,1,6,2,2],
  #[14,2,0,0,0,0,2,4,6],
  #[8,1,0,2,0,0,4,4,6],
  #[3,0,0,4,0,0,4,4,6],
  #[11,0,1,1,0,0,4,4,6],
  #[3,2,0,3,0,0,4,3,4],
  #[11,2,1,0,0,0,3,4,6],
  #[6,1,1,2,0,0,4,2,2],
  #[16,1,0,0,0,0,2,4,6],
  #[10,0,0,2,0,0,4,4,6],
  #[0,2,1,3,0,0,4,4,6],
  #[12,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 13 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w28 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,1,2],
  #[19,0,0,0,0,0,1,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,1,1],
  #[19,0,0,0,0,0,1,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,1,1],
  #[19,0,0,0,0,0,1,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,1,1],
  #[19,0,0,0,0,0,1,4,6],
  #[12,0,1,1,0,0,4,4,6],
  #[9,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 13 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,5,10],
  #[13,1,0,0,1,0,5,4,6],
  #[8,0,0,3,0,0,4,4,6],
  #[3,1,0,4,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[9,2,1,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,4,6],
  #[3,1,0,4,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[9,2,1,1,0,0,4,4,6],
  #[8,0,0,3,0,0,4,4,6],
  #[3,1,0,4,0,0,4,3,4],
  #[16,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 13 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,6,12],
  #[9,1,0,1,0,1,6,4,6],
  #[3,0,1,4,0,0,4,3,4],
  #[18,0,1,0,0,0,3,4,6],
  #[13,2,0,1,0,0,4,4,6],
  #[11,1,0,2,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[2,2,1,3,0,0,4,4,6],
  #[1,1,1,4,0,0,4,3,4],
  #[16,1,1,0,0,0,3,4,6],
  #[14,0,1,1,0,0,4,4,6],
  #[9,2,0,2,0,0,4,4,6],
  #[8,1,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 13 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

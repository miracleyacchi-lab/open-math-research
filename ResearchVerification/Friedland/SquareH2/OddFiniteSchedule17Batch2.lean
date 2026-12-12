import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w26 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,2,4],
  #[8,6,0,0,0,0,2,2,2],
  #[0,10,0,0,0,0,2,3,4],
  #[4,2,4,0,0,0,3,3,4],
  #[3,0,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,2,2],
  #[12,4,0,0,0,0,2,2,2],
  #[5,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 8 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w27 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,6],
  #[3,0,6,0,0,0,3,3,4],
  #[1,0,7,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,2,2],
  #[15,3,0,0,0,0,2,2,2],
  #[9,6,0,0,0,0,2,2,2],
  #[3,9,0,0,0,0,2,3,4],
  #[10,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 8 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w28 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,3,6],
  #[19,0,1,0,0,0,3,3,4],
  #[15,2,1,0,0,0,3,3,4],
  #[14,1,2,0,0,0,3,3,4],
  #[13,0,3,0,0,0,3,3,4],
  #[9,2,3,0,0,0,3,3,4],
  #[8,1,4,0,0,0,3,3,4],
  #[8,0,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 8 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,8],
  #[10,1,1,2,0,0,4,3,4],
  #[4,2,5,0,0,0,3,3,4],
  #[5,0,6,0,0,0,3,3,4],
  #[3,1,6,0,0,0,3,3,4],
  #[1,2,6,0,0,0,3,3,4],
  #[2,0,7,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 8 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

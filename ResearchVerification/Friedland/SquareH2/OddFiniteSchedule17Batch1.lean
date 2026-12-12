import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w22 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,3,6],
  #[5,0,4,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,2,2],
  #[0,8,0,0,0,0,2,3,4],
  #[0,1,5,0,0,0,3,2,2],
  #[10,3,0,0,0,0,2,3,4],
  #[4,2,3,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 8 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w23 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,1,2],
  #[17,0,0,0,0,0,1,2,2],
  #[3,7,0,0,0,0,2,3,4],
  #[2,2,4,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[3,7,0,0,0,0,2,3,4],
  #[2,2,4,0,0,0,3,1,1],
  #[18,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_23 : Valid 8 23 (by decide) w23 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w24 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,4],
  #[0,9,0,0,0,0,2,3,4],
  #[4,0,5,0,0,0,3,1,1],
  #[18,0,0,0,0,0,1,2,2],
  #[6,6,0,0,0,0,2,3,4],
  #[6,0,4,0,0,0,3,3,4],
  #[1,0,6,0,0,0,3,2,2],
  #[17,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 8 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w25 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,4,8],
  #[4,2,0,3,0,0,4,2,2],
  #[17,1,0,0,0,0,2,2,2],
  #[7,6,0,0,0,0,2,3,4],
  #[6,2,3,0,0,0,3,3,4],
  #[3,1,5,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,2,2],
  #[10,5,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 8 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

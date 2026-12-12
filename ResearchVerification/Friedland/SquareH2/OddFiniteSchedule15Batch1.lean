import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w21 : Array (Array ℕ) := #[#[24,0,0,0,0,0,1,1,2],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[17,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 7 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w22 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[8,0,3,0,0,0,3,3,4],
  #[7,2,2,0,0,0,3,3,4],
  #[9,1,2,0,0,0,3,3,4],
  #[11,0,2,0,0,0,3,3,4],
  #[10,2,1,0,0,0,3,3,4],
  #[13,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 7 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w23 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,1,2],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_23 : Valid 7 23 (by decide) w23 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w24 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,2,4],
  #[5,7,0,0,0,0,2,2,2],
  #[11,4,0,0,0,0,2,2,2],
  #[17,1,0,0,0,0,2,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 7 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

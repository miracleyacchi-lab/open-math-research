import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w25 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,3,6],
  #[2,0,6,0,0,0,3,3,4],
  #[4,2,4,0,0,0,3,2,2],
  #[0,10,0,0,0,0,2,2,2],
  #[8,6,0,0,0,0,2,2,2],
  #[16,2,0,0,0,0,2,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 7 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,3,6],
  #[9,0,5,0,0,0,3,2,2],
  #[12,6,0,0,0,0,2,1,1],
  #[23,0,0,0,0,0,1,3,4],
  #[4,1,6,0,0,0,3,2,2],
  #[4,10,0,0,0,0,2,2,2],
  #[22,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 7 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,1,2],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[7,9,0,0,0,0,2,1,1],
  #[24,0,0,0,0,0,1,3,4],
  #[5,1,6,0,0,0,3,2,2],
  #[7,9,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 7 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,2,4],
  #[6,11,0,0,0,0,2,1,1],
  #[27,0,0,0,0,0,1,3,4],
  #[10,0,6,0,0,0,3,2,2],
  #[19,4,0,0,0,0,2,3,4],
  #[5,1,7,0,0,0,3,2,2],
  #[12,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 7 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

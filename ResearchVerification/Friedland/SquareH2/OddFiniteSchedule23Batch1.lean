import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,4,8],
  #[15,0,1,1,0,0,4,4,6],
  #[11,0,1,2,0,0,4,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[4,0,1,4,0,0,4,3,4],
  #[17,1,1,0,0,0,3,4,6],
  #[13,1,1,1,0,0,4,4,6],
  #[9,1,1,2,0,0,4,4,6],
  #[5,1,1,3,0,0,4,4,6],
  #[2,1,1,4,0,0,4,3,4],
  #[16,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 11 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w31 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,6,12],
  #[13,0,0,1,0,1,6,4,6],
  #[5,1,0,4,0,0,4,4,6],
  #[1,2,1,4,0,0,4,3,4],
  #[20,0,1,0,0,0,3,4,6],
  #[17,1,0,1,0,0,4,4,6],
  #[12,2,1,1,0,0,4,4,6],
  #[12,0,1,2,0,0,4,4,6],
  #[9,1,0,3,0,0,4,4,6],
  #[4,2,1,3,0,0,4,4,6],
  #[6,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 11 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,3,6],
  #[21,0,1,0,0,0,3,3,4],
  #[17,2,1,0,0,0,3,4,6],
  #[18,1,0,1,0,0,4,4,6],
  #[17,0,1,1,0,0,4,4,6],
  #[13,2,1,1,0,0,4,4,6],
  #[14,1,0,2,0,0,4,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[9,2,1,2,0,0,4,4,6],
  #[10,1,0,3,0,0,4,4,6],
  #[11,0,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 11 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,12],
  #[16,0,1,0,0,1,6,4,6],
  #[11,1,0,3,0,0,4,4,6],
  #[9,2,0,3,0,0,4,4,6],
  #[10,0,1,3,0,0,4,4,6],
  #[8,1,1,3,0,0,4,4,6],
  #[6,2,1,3,0,0,4,4,6],
  #[9,0,0,4,0,0,4,4,6],
  #[7,1,0,4,0,0,4,4,6],
  #[5,2,0,4,0,0,4,4,6],
  #[7,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 11 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

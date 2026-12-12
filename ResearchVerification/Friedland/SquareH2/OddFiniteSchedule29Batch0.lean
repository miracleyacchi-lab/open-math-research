import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w29 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,6,12],
  #[9,1,1,0,0,1,6,5,8],
  #[12,0,1,0,1,0,5,4,6],
  #[14,1,0,1,0,0,4,2,2],
  #[17,1,0,0,0,0,2,4,6],
  #[1,2,1,3,0,0,4,5,8],
  #[9,1,0,1,1,0,5,5,8],
  #[13,1,0,0,1,0,5,3,4],
  #[12,2,1,0,0,0,3,4,6],
  #[1,0,1,4,0,0,4,4,6],
  #[5,0,1,3,0,0,4,4,6],
  #[9,0,1,2,0,0,4,4,6],
  #[13,0,1,1,0,0,4,3,4],
  #[17,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 14 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,4],
  #[18,1,0,0,0,0,2,4,6],
  #[6,0,1,3,0,0,4,4,6],
  #[13,0,0,2,0,0,4,3,4],
  #[17,0,1,0,0,0,3,4,6],
  #[2,2,1,3,0,0,4,5,8],
  #[11,1,1,0,1,0,5,3,4],
  #[13,2,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,5,8],
  #[12,0,0,1,1,0,5,4,6],
  #[14,1,0,1,0,0,4,4,6],
  #[2,0,1,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[14,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 14 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w31 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,10],
  #[14,1,0,0,1,0,5,4,6],
  #[1,1,1,4,0,0,4,4,6],
  #[11,0,1,2,0,0,4,2,2],
  #[17,2,0,0,0,0,2,5,8],
  #[10,0,1,1,1,0,5,4,6],
  #[17,0,0,1,0,0,4,5,8],
  #[9,0,1,0,2,0,5,5,8],
  #[16,0,0,0,1,0,5,4,6],
  #[3,0,1,4,0,0,4,5,8],
  #[12,1,1,0,1,0,5,2,2],
  #[19,1,0,0,0,0,2,4,6],
  #[10,0,0,3,0,0,4,3,4],
  #[16,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 14 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,5,10],
  #[10,0,1,0,2,0,5,4,6],
  #[16,1,0,1,0,0,4,5,8],
  #[10,0,0,2,1,0,5,4,6],
  #[18,0,0,1,0,0,4,5,8],
  #[11,1,0,0,2,0,5,3,4],
  #[15,2,1,0,0,0,3,5,8],
  #[13,0,0,0,2,0,5,3,4],
  #[17,1,1,0,0,0,3,5,8],
  #[11,0,1,1,1,0,5,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[11,0,0,3,0,0,4,2,2],
  #[18,2,0,0,0,0,2,5,8],
  #[13,1,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 14 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

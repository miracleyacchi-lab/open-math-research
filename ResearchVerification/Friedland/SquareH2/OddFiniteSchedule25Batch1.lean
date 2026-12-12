import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w29 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,3,6],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[10,2,1,1,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[9,0,0,3,0,0,4,4,6],
  #[10,2,1,1,0,0,4,3,4],
  #[15,1,1,0,0,0,3,4,6],
  #[3,1,0,4,0,0,4,4,6],
  #[10,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 12 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,5,10],
  #[12,1,1,0,1,0,5,3,4],
  #[16,1,1,0,0,0,3,4,6],
  #[3,2,1,3,0,0,4,4,6],
  #[12,1,0,2,0,0,4,3,4],
  #[18,0,1,0,0,0,3,4,6],
  #[5,1,1,3,0,0,4,4,6],
  #[14,0,0,2,0,0,4,2,2],
  #[17,2,0,0,0,0,2,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[11,2,1,1,0,0,4,2,2],
  #[21,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 12 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w31 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,6,12],
  #[9,0,0,2,0,1,6,4,6],
  #[12,0,1,2,0,0,4,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[8,0,1,3,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[4,0,1,4,0,0,4,4,6],
  #[12,0,1,2,0,0,4,3,4],
  #[19,0,1,0,0,0,3,4,6],
  #[8,0,1,3,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[5,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 12 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,4,8],
  #[16,0,1,1,0,0,4,4,6],
  #[6,1,0,4,0,0,4,4,6],
  #[14,1,1,1,0,0,4,4,6],
  #[4,2,0,4,0,0,4,4,6],
  #[12,2,1,1,0,0,4,4,6],
  #[5,0,1,4,0,0,4,4,6],
  #[15,0,0,2,0,0,4,4,6],
  #[3,1,1,4,0,0,4,4,6],
  #[13,1,0,2,0,0,4,4,6],
  #[1,2,1,4,0,0,4,4,6],
  #[13,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 12 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

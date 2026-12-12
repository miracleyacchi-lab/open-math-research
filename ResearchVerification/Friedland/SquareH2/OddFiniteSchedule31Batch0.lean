import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w31 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,5,10],
  #[11,0,0,0,2,0,5,5,8],
  #[8,0,1,0,2,0,5,5,8],
  #[7,0,0,1,2,0,5,5,8],
  #[5,0,1,1,2,0,5,2,2],
  #[17,2,0,0,0,0,2,3,4],
  #[14,2,1,0,0,0,3,4,6],
  #[13,2,0,1,0,0,4,5,8],
  #[14,1,0,0,1,0,5,5,8],
  #[11,1,1,0,1,0,5,5,8],
  #[10,1,0,1,1,0,5,5,8],
  #[11,0,0,0,2,0,5,5,8],
  #[8,0,1,0,2,0,5,5,8],
  #[7,0,0,1,2,0,5,5,8],
  #[6,0,1,1,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 15 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,1,2],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[23,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 15 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,4,8],
  #[15,0,0,2,0,0,4,4,6],
  #[16,0,1,1,0,0,4,4,6],
  #[19,0,0,1,0,0,4,3,4],
  #[19,0,1,0,0,0,3,5,8],
  #[5,0,0,2,2,0,5,5,8],
  #[6,0,1,1,2,0,5,5,8],
  #[9,0,0,1,2,0,5,5,8],
  #[10,0,1,0,2,0,5,5,8],
  #[13,0,0,0,2,0,5,5,8],
  #[12,1,0,1,1,0,5,5,8],
  #[13,1,1,0,1,0,5,5,8],
  #[16,1,0,0,1,0,5,4,6],
  #[15,2,0,1,0,0,4,3,4],
  #[17,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 15 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,12],
  #[11,0,1,1,0,1,6,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[16,0,0,2,0,0,4,4,6],
  #[20,0,0,1,0,0,4,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[8,1,0,1,2,0,5,5,8],
  #[12,1,0,0,2,0,5,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[17,0,1,1,0,0,4,3,4],
  #[20,0,1,0,0,0,3,5,8],
  #[9,0,0,0,3,0,5,5,8],
  #[9,1,1,0,2,0,5,4,6],
  #[12,0,0,3,0,0,4,4,6],
  #[17,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 15 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

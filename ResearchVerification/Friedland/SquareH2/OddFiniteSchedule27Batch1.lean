import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w31 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,3,6],
  #[19,0,1,0,0,0,3,3,4],
  #[15,2,1,0,0,0,3,4,6],
  #[16,1,0,1,0,0,4,4,6],
  #[15,0,1,1,0,0,4,4,6],
  #[11,2,1,1,0,0,4,4,6],
  #[12,1,0,2,0,0,4,4,6],
  #[11,0,1,2,0,0,4,4,6],
  #[7,2,1,2,0,0,4,4,6],
  #[8,1,0,3,0,0,4,4,6],
  #[7,0,1,3,0,0,4,4,6],
  #[3,2,1,3,0,0,4,4,6],
  #[6,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 13 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,6,12],
  #[15,1,0,0,0,1,6,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[10,1,1,2,0,0,4,4,6],
  #[11,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 13 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,12],
  #[10,0,1,0,1,1,6,4,6],
  #[6,1,0,4,0,0,4,4,6],
  #[7,1,1,3,0,0,4,5,8],
  #[12,0,1,1,1,0,5,5,8],
  #[15,0,0,1,1,0,5,5,8],
  #[16,0,1,0,1,0,5,5,8],
  #[19,0,0,0,1,0,5,4,6],
  #[18,1,0,1,0,0,4,3,4],
  #[19,1,1,0,0,0,3,2,2],
  #[21,1,0,0,0,0,2,4,6],
  #[4,0,0,5,0,0,4,4,6],
  #[7,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 13 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,8],
  #[18,0,1,1,0,0,4,3,4],
  #[19,1,1,0,0,0,3,4,6],
  #[1,2,0,5,0,0,4,4,6],
  #[6,0,1,4,0,0,4,5,8],
  #[12,0,0,2,1,0,5,5,8],
  #[14,1,0,1,1,0,5,4,6],
  #[17,0,0,2,0,0,4,4,6],
  #[19,1,0,1,0,0,4,2,2],
  #[20,2,0,0,0,0,2,4,6],
  #[5,0,0,5,0,0,4,4,6],
  #[7,1,0,4,0,0,4,5,8],
  #[16,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 13 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

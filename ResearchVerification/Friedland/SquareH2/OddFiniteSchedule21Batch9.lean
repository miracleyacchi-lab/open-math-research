import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w83 : Array (Array ℕ) := #[#[111,0,0,0,0,0,1,6,12],
  #[47,1,1,0,1,3,6,5,8],
  #[65,0,0,1,1,0,5,4,6],
  #[37,1,0,9,0,0,4,4,6],
  #[66,0,0,2,0,0,4,4,6],
  #[40,0,1,8,0,0,4,4,6],
  #[66,2,0,1,0,0,4,4,6],
  #[40,2,1,7,0,0,4,3,4],
  #[69,1,1,0,0,0,3,4,6],
  #[45,1,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_83 : Valid 10 83 (by decide) w83 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w88 : Array (Array ℕ) := #[#[119,0,0,0,0,0,1,4,8],
  #[71,0,0,2,0,0,4,5,8],
  #[52,0,1,1,4,0,5,4,6],
  #[20,2,0,14,0,0,4,5,8],
  #[60,0,0,1,3,0,5,4,6],
  #[30,1,0,12,0,0,4,5,8],
  #[66,0,1,0,2,0,5,4,6],
  #[40,0,0,10,0,0,4,5,8],
  #[74,0,0,0,1,0,5,5,8],
  #[54,1,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_88 : Valid 10 88 (by decide) w88 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w93 : Array (Array ℕ) := #[#[126,0,0,0,0,0,1,6,12],
  #[59,0,1,0,2,2,6,4,6],
  #[24,1,1,14,0,0,4,5,8],
  #[67,1,0,0,3,0,5,5,8],
  #[51,0,0,1,6,0,5,4,6],
  #[77,0,1,1,0,0,4,5,8],
  #[59,1,1,0,4,0,5,4,6],
  #[31,1,0,13,0,0,4,5,8],
  #[71,0,0,2,1,0,5,5,8],
  #[54,1,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_93 : Valid 10 93 (by decide) w93 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w100 : Array (Array ℕ) := #[#[136,0,0,0,0,0,1,6,12],
  #[49,0,1,0,2,5,6,5,8],
  #[74,1,0,0,3,0,5,5,8],
  #[58,0,1,0,6,0,5,4,6],
  #[25,2,1,15,0,0,4,5,8],
  #[74,0,0,3,1,0,5,5,8],
  #[61,0,0,0,6,0,5,4,6],
  #[28,2,0,15,0,0,4,5,8],
  #[75,0,1,2,1,0,5,5,8],
  #[61,1,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_100 : Valid 10 100 (by decide) w100 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

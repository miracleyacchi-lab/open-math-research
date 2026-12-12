import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w90 : Array (Array ℕ) := #[#[120,0,0,0,0,0,1,6,12],
  #[47,0,0,0,2,4,6,5,8],
  #[56,1,1,0,4,0,5,4,6],
  #[72,2,0,1,0,0,4,5,8],
  #[49,1,0,0,6,0,5,5,8],
  #[64,0,1,2,1,0,5,5,8],
  #[39,0,0,3,6,0,5,5,8],
  #[58,0,0,2,3,0,5,4,6],
  #[76,0,0,1,0,0,4,5,8],
  #[49,0,1,1,5,0,5,5,8],
  #[68,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_90 : Valid 11 90 (by decide) w90 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w93 : Array (Array ℕ) := #[#[125,0,0,0,0,0,1,6,12],
  #[67,2,0,0,0,2,6,5,8],
  #[39,1,1,0,8,0,5,5,8],
  #[59,1,1,0,4,0,5,3,4],
  #[78,1,1,0,0,0,3,5,8],
  #[55,0,0,1,5,0,5,5,8],
  #[74,0,0,1,1,0,5,5,8],
  #[47,0,0,3,5,0,5,5,8],
  #[66,0,0,3,1,0,5,5,8],
  #[44,0,0,0,8,0,5,5,8],
  #[64,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_93 : Valid 11 93 (by decide) w93 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w98 : Array (Array ℕ) := #[#[132,0,0,0,0,0,1,6,12],
  #[59,0,0,0,0,5,6,5,8],
  #[71,0,0,3,1,0,5,5,8],
  #[47,0,0,3,6,0,5,5,8],
  #[71,1,0,0,3,0,5,5,8],
  #[47,1,0,0,8,0,5,5,8],
  #[68,1,1,0,3,0,5,5,8],
  #[44,1,1,0,8,0,5,5,8],
  #[67,1,0,1,3,0,5,5,8],
  #[43,1,0,1,8,0,5,5,8],
  #[69,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_98 : Valid 11 98 (by decide) w98 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w103 : Array (Array ℕ) := #[#[140,0,0,0,0,0,1,6,12],
  #[83,0,0,1,0,1,6,5,8],
  #[57,0,1,1,6,0,5,4,6],
  #[82,0,1,2,0,0,4,5,8],
  #[61,0,1,0,6,0,5,4,6],
  #[86,0,1,1,0,0,4,5,8],
  #[63,1,0,1,5,0,5,3,4],
  #[90,0,1,0,0,0,3,5,8],
  #[66,1,0,0,5,0,5,5,8],
  #[42,0,1,1,9,0,5,5,8],
  #[68,0,1,2,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_103 : Valid 11 103 (by decide) w103 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

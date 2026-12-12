import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w66 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,5,10],
  #[46,0,0,0,2,0,5,5,8],
  #[38,0,1,0,3,0,5,5,8],
  #[32,0,0,1,4,0,5,5,8],
  #[25,0,1,1,5,0,5,4,6],
  #[50,1,0,1,0,0,4,5,8],
  #[46,0,0,0,2,0,5,5,8],
  #[38,0,1,0,3,0,5,5,8],
  #[32,0,0,1,4,0,5,5,8],
  #[25,0,1,1,5,0,5,4,6],
  #[50,1,0,1,0,0,4,5,8],
  #[47,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 12 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w67 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,6,12],
  #[35,0,0,1,0,3,6,5,8],
  #[25,0,1,0,6,0,5,4,6],
  #[50,0,1,1,0,0,4,5,8],
  #[45,1,0,0,2,0,5,5,8],
  #[39,0,1,0,3,0,5,5,8],
  #[31,0,1,2,3,0,5,5,8],
  #[27,1,0,1,5,0,5,3,4],
  #[54,0,1,0,0,0,3,4,6],
  #[46,0,1,2,0,0,4,5,8],
  #[41,1,0,1,2,0,5,5,8],
  #[36,0,1,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 12 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w70 : Array (Array ℕ) := #[#[90,0,0,0,0,0,1,4,8],
  #[52,0,0,2,0,0,4,5,8],
  #[50,0,0,0,2,0,5,5,8],
  #[43,0,0,3,1,0,5,5,8],
  #[41,0,0,1,3,0,5,5,8],
  #[35,1,1,0,4,0,5,5,8],
  #[32,0,0,2,4,0,5,5,8],
  #[30,0,0,0,6,0,5,5,8],
  #[24,0,0,3,5,0,5,4,6],
  #[54,1,0,1,0,0,4,4,6],
  #[49,0,1,2,0,0,4,5,8],
  #[48,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 12 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w71 : Array (Array ℕ) := #[#[91,0,0,0,0,0,1,6,12],
  #[41,1,0,0,0,3,6,5,8],
  #[33,0,1,0,5,0,5,5,8],
  #[31,0,0,0,6,0,5,5,8],
  #[26,1,0,1,6,0,5,3,4],
  #[56,1,1,0,0,0,3,5,8],
  #[54,1,0,0,1,0,5,4,6],
  #[49,0,0,3,0,0,4,5,8],
  #[45,0,1,2,1,0,5,5,8],
  #[43,0,0,2,2,0,5,5,8],
  #[39,0,1,1,3,0,5,5,8],
  #[38,0,0,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_71 : Valid 12 71 (by decide) w71 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

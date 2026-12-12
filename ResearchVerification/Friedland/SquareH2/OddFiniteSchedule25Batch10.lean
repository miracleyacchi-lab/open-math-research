import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w74 : Array (Array ℕ) := #[#[96,0,0,0,0,0,1,3,6],
  #[57,2,1,0,0,0,3,4,6],
  #[56,2,0,1,0,0,4,5,8],
  #[57,1,0,0,1,0,5,5,8],
  #[54,1,1,0,1,0,5,5,8],
  #[53,1,0,1,1,0,5,5,8],
  #[54,0,0,0,2,0,5,5,8],
  #[51,0,1,0,2,0,5,5,8],
  #[50,0,0,1,2,0,5,5,8],
  #[47,0,1,1,2,0,5,5,8],
  #[46,0,0,2,2,0,5,5,8],
  #[44,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_74 : Valid 12 74 (by decide) w74 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w75 : Array (Array ℕ) := #[#[97,0,0,0,0,0,1,6,12],
  #[48,0,0,0,1,2,6,5,8],
  #[42,0,0,2,3,0,5,5,8],
  #[40,1,1,0,4,0,5,5,8],
  #[41,0,0,1,4,0,5,5,8],
  #[38,0,0,3,3,0,5,5,8],
  #[40,0,0,0,5,0,5,5,8],
  #[37,0,0,2,4,0,5,5,8],
  #[35,1,1,0,5,0,5,5,8],
  #[36,0,0,1,5,0,5,5,8],
  #[33,0,0,3,4,0,5,5,8],
  #[36,0,0,0,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 12 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w78 : Array (Array ℕ) := #[#[101,0,0,0,0,0,1,6,12],
  #[34,1,1,0,1,4,6,5,8],
  #[30,0,0,2,6,0,5,5,8],
  #[33,0,0,0,7,0,5,5,8],
  #[31,0,0,3,5,0,5,5,8],
  #[34,0,0,1,6,0,5,5,8],
  #[33,1,1,0,6,0,5,5,8],
  #[35,0,0,2,5,0,5,5,8],
  #[38,0,0,0,6,0,5,5,8],
  #[36,0,0,3,4,0,5,5,8],
  #[39,0,0,1,5,0,5,5,8],
  #[39,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_78 : Valid 12 78 (by decide) w78 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w81 : Array (Array ℕ) := #[#[106,0,0,0,0,0,1,6,12],
  #[57,1,0,0,0,2,6,5,8],
  #[55,0,1,2,1,0,5,5,8],
  #[59,0,1,1,1,0,5,5,8],
  #[63,0,1,0,1,0,5,4,6],
  #[65,1,0,1,0,0,4,2,2],
  #[68,1,0,0,0,0,2,5,8],
  #[30,0,1,2,6,0,5,5,8],
  #[34,0,1,1,6,0,5,5,8],
  #[38,0,1,0,6,0,5,5,8],
  #[40,1,0,1,5,0,5,5,8],
  #[45,1,0,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_81 : Valid 12 81 (by decide) w81 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

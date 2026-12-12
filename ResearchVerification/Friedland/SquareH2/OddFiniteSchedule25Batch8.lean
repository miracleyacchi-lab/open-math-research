import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w60 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,6,12],
  #[38,0,0,0,0,2,6,5,8],
  #[26,0,0,0,5,0,5,5,8],
  #[43,1,0,0,1,0,5,5,8],
  #[33,1,0,0,3,0,5,5,8],
  #[24,1,0,0,5,0,5,4,6],
  #[42,0,0,2,0,0,4,5,8],
  #[32,0,0,2,2,0,5,5,8],
  #[23,0,0,2,4,0,5,5,8],
  #[42,0,1,0,1,0,5,5,8],
  #[32,0,1,0,3,0,5,5,8],
  #[24,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 12 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w61 : Array (Array ℕ) := #[#[76,0,0,0,0,0,1,6,12],
  #[24,1,1,0,1,3,6,4,6],
  #[39,0,0,3,0,0,4,5,8],
  #[30,1,0,1,3,0,5,5,8],
  #[23,0,0,1,5,0,5,4,6],
  #[40,0,1,2,0,0,4,5,8],
  #[31,1,1,0,3,0,5,5,8],
  #[24,0,1,0,5,0,5,4,6],
  #[43,0,0,2,0,0,4,5,8],
  #[34,1,0,0,3,0,5,5,8],
  #[27,0,0,0,5,0,5,4,6],
  #[45,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 12 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,6,12],
  #[38,0,0,2,0,1,6,5,8],
  #[27,0,1,2,3,0,5,2,2],
  #[48,2,0,0,0,0,2,5,8],
  #[42,0,0,0,2,0,5,5,8],
  #[30,0,0,3,2,0,5,5,8],
  #[24,0,0,1,5,0,5,5,8],
  #[44,0,1,0,1,0,5,5,8],
  #[35,1,0,0,3,0,5,5,8],
  #[26,0,1,1,4,0,5,4,6],
  #[48,0,0,1,0,0,4,5,8],
  #[38,1,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 12 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w63 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,6,12],
  #[28,0,0,2,0,3,6,4,6],
  #[45,0,0,2,0,0,4,5,8],
  #[36,0,1,1,2,0,5,5,8],
  #[30,0,0,1,4,0,5,2,2],
  #[51,1,0,0,0,0,2,4,6],
  #[41,0,0,3,0,0,4,5,8],
  #[32,0,1,2,2,0,5,5,8],
  #[26,0,0,2,4,0,5,4,6],
  #[47,1,0,1,0,0,4,5,8],
  #[38,1,1,0,2,0,5,5,8],
  #[32,1,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 12 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

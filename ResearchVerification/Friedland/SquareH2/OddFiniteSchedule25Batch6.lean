import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[19,2,0,0,0,3,6,5,8],
  #[24,0,1,1,2,0,5,5,8],
  #[33,1,0,0,1,0,5,5,8],
  #[18,0,0,2,3,0,5,5,8],
  #[26,1,1,0,2,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[20,1,0,1,3,0,5,5,8],
  #[29,0,1,1,1,0,5,2,2],
  #[38,1,0,0,0,0,2,5,8],
  #[23,0,0,2,2,0,5,5,8],
  #[32,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 12 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w51 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,5,10],
  #[32,0,0,0,2,0,5,1,1],
  #[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[22,0,0,0,4,0,5,5,8],
  #[32,0,0,0,2,0,5,1,1],
  #[41,0,0,0,0,0,1,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[22,0,0,0,4,0,5,5,8],
  #[33,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 12 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[21,1,1,0,1,2,6,5,8],
  #[29,0,0,2,1,0,5,5,8],
  #[16,1,0,0,5,0,5,5,8],
  #[26,0,1,1,2,0,5,4,6],
  #[36,1,0,1,0,0,4,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[32,1,1,0,1,0,5,5,8],
  #[20,0,1,0,4,0,5,5,8],
  #[30,1,0,0,2,0,5,5,8],
  #[18,0,0,0,5,0,5,5,8],
  #[27,0,0,3,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 12 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,6,12],
  #[35,1,0,0,0,1,6,5,8],
  #[19,1,1,0,4,0,5,5,8],
  #[33,0,0,0,2,0,5,5,8],
  #[17,0,0,3,3,0,5,5,8],
  #[29,1,1,0,2,0,5,1,1],
  #[43,0,0,0,0,0,1,5,8],
  #[27,0,0,3,1,0,5,3,4],
  #[38,1,1,0,0,0,3,5,8],
  #[26,0,0,2,2,0,5,4,6],
  #[35,2,0,1,0,0,4,5,8],
  #[26,0,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 12 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w53 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[33,0,1,0,0,1,6,5,8],
  #[27,0,0,0,3,0,5,5,8],
  #[20,0,0,2,3,0,5,2,2],
  #[38,2,0,0,0,0,2,5,8],
  #[32,1,1,0,1,0,5,5,8],
  #[28,0,0,1,2,0,5,5,8],
  #[20,0,0,3,2,0,5,5,8],
  #[18,0,0,0,5,0,5,5,8],
  #[37,0,0,0,1,0,5,5,8],
  #[29,0,0,2,1,0,5,5,8],
  #[22,1,1,0,3,0,5,5,8],
  #[19,0,0,1,4,0,5,4,6],
  #[39,0,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 14 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w54 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[23,0,0,2,0,2,6,5,8],
  #[16,0,0,2,4,0,5,4,6],
  #[36,0,1,1,0,0,4,5,8],
  #[31,0,1,1,1,0,5,5,8],
  #[26,0,1,1,2,0,5,5,8],
  #[21,0,1,1,3,0,5,5,8],
  #[17,0,1,1,4,0,5,4,6],
  #[39,0,0,1,0,0,4,6,10],
  #[35,1,0,0,0,1,6,5,8],
  #[29,0,0,1,2,0,5,5,8],
  #[24,0,0,1,3,0,5,5,8],
  #[20,0,0,1,4,0,5,3,4],
  #[41,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 14 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w55 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,4,8],
  #[36,0,0,2,0,0,4,5,8],
  #[34,0,0,0,2,0,5,5,8],
  #[27,0,0,3,1,0,5,5,8],
  #[25,0,0,1,3,0,5,5,8],
  #[19,1,1,0,4,0,5,5,8],
  #[17,0,0,2,4,0,5,4,6],
  #[40,0,0,1,0,0,4,5,8],
  #[34,1,1,0,1,0,5,6,10],
  #[32,1,0,1,0,1,6,6,10],
  #[32,0,0,0,0,2,6,5,8],
  #[22,0,0,3,2,0,5,5,8],
  #[21,0,0,1,4,0,5,1,1],
  #[45,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 14 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[27,1,0,1,0,2,6,5,8],
  #[22,0,1,0,4,0,5,5,8],
  #[18,0,1,1,4,0,5,5,8],
  #[15,0,1,2,4,0,5,4,6],
  #[41,0,0,1,0,0,4,4,6],
  #[37,0,0,2,0,0,4,6,10],
  #[36,0,1,0,0,1,6,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[33,0,0,0,0,2,6,5,8],
  #[26,0,0,1,3,0,5,5,8],
  #[22,0,0,2,3,0,5,5,8],
  #[18,0,0,3,3,0,5,5,8],
  #[17,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 14 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

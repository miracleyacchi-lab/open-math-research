import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w55 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[29,0,1,1,0,1,6,6,10],
  #[26,0,0,0,1,2,6,2,2],
  #[38,2,0,0,0,0,2,6,10],
  #[33,0,1,0,0,1,6,6,10],
  #[25,1,1,0,0,2,6,6,10],
  #[21,0,0,0,2,2,6,4,6],
  #[34,0,0,2,0,0,4,6,10],
  #[28,0,1,0,1,1,6,6,10],
  #[21,1,1,0,1,2,6,4,6],
  #[38,0,0,1,0,0,4,6,10],
  #[30,1,0,1,0,1,6,6,10],
  #[24,0,1,0,2,1,6,1,1],
  #[42,0,0,0,0,0,1,6,10],
  #[34,1,0,0,0,1,6,6,10],
  #[26,2,0,0,0,2,6,6,10],
  #[23,0,1,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 17 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[21,1,1,0,0,3,6,4,6],
  #[35,2,0,1,0,0,4,6,10],
  #[31,1,0,1,0,1,6,6,10],
  #[27,0,0,1,0,2,6,6,10],
  #[22,0,0,0,2,2,6,4,6],
  #[36,0,1,1,0,0,4,5,8],
  #[30,0,1,0,2,0,5,6,10],
  #[25,1,0,1,0,2,6,6,10],
  #[22,0,0,1,0,3,6,5,8],
  #[38,0,0,0,1,0,5,6,10],
  #[30,0,1,1,0,1,6,6,10],
  #[24,0,1,0,2,1,6,6,10],
  #[20,1,0,1,0,3,6,5,8],
  #[36,1,0,0,1,0,5,6,10],
  #[32,0,0,0,1,1,6,6,10],
  #[25,0,1,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 17 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w57 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[34,2,0,0,0,1,6,6,10],
  #[30,0,1,0,1,1,6,6,10],
  #[25,0,1,1,0,2,6,6,10],
  #[23,0,0,0,2,2,6,3,4],
  #[37,2,1,0,0,0,3,6,10],
  #[36,1,0,0,0,1,6,6,10],
  #[30,0,0,2,0,1,6,6,10],
  #[25,0,1,0,2,1,6,6,10],
  #[22,1,1,0,0,3,6,3,4],
  #[39,1,1,0,0,0,3,6,10],
  #[38,0,0,0,0,1,6,6,10],
  #[31,1,0,0,1,1,6,6,10],
  #[26,1,0,1,0,2,6,6,10],
  #[24,0,1,0,0,3,6,3,4],
  #[41,0,1,0,0,0,3,5,8],
  #[35,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 17 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w58 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[26,1,0,0,1,2,6,6,10],
  #[22,1,1,0,0,3,6,6,10],
  #[20,0,0,2,0,3,6,4,6],
  #[37,2,0,1,0,0,4,6,10],
  #[37,1,0,0,0,1,6,6,10],
  #[32,0,1,1,0,1,6,6,10],
  #[29,2,0,0,0,2,6,6,10],
  #[28,0,0,0,1,2,6,6,10],
  #[24,0,1,0,0,3,6,6,10],
  #[21,1,0,0,1,3,6,4,6],
  #[39,1,0,1,0,0,4,6,10],
  #[39,0,0,0,0,1,6,5,8],
  #[32,0,1,0,2,0,5,6,10],
  #[31,1,0,0,0,2,6,6,10],
  #[26,0,1,1,0,2,6,6,10],
  #[25,2,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 17 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

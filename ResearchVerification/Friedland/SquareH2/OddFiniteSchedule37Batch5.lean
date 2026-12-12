import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w57 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,5,10],
  #[31,0,1,0,2,0,5,2,2],
  #[41,1,0,0,0,0,2,6,10],
  #[28,0,0,0,2,1,6,5,8],
  #[35,0,1,0,1,0,5,6,10],
  #[22,2,0,0,0,3,6,6,10],
  #[33,0,0,0,1,1,6,3,4],
  #[40,0,1,0,0,0,3,6,10],
  #[26,1,0,1,0,2,6,6,10],
  #[37,0,0,0,0,1,6,6,10],
  #[21,1,1,0,0,3,6,6,10],
  #[30,0,0,2,0,1,6,3,4],
  #[36,2,1,0,0,0,3,6,10],
  #[25,0,1,1,0,2,6,6,10],
  #[33,2,0,0,0,1,6,6,10],
  #[22,0,0,1,0,3,6,6,10],
  #[28,1,1,0,1,1,6,4,6],
  #[38,1,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 18 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w58 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[23,2,0,0,0,3,6,6,10],
  #[34,0,0,1,0,1,6,6,10],
  #[21,1,0,1,0,3,6,6,10],
  #[31,1,0,0,1,1,6,6,10],
  #[19,0,0,2,0,3,6,6,10],
  #[31,1,0,0,0,2,6,3,4],
  #[37,2,1,0,0,0,3,6,10],
  #[29,0,0,1,0,2,6,5,8],
  #[39,0,0,0,1,0,5,6,10],
  #[26,1,0,0,1,2,6,6,10],
  #[38,0,0,0,0,1,6,6,10],
  #[25,1,0,0,0,3,6,5,8],
  #[34,0,0,0,2,0,5,6,10],
  #[23,0,0,1,0,3,6,6,10],
  #[33,0,0,0,1,1,6,6,10],
  #[20,1,0,0,1,3,6,6,10],
  #[34,0,0,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 18 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w59 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,6,12],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[39,0,0,0,0,1,6,6,10],
  #[24,1,1,0,1,2,6,6,10],
  #[40,0,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 18 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w60 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,6,12],
  #[28,0,1,1,0,2,6,4,6],
  #[42,0,0,1,0,0,4,6,10],
  #[30,2,0,0,0,2,6,6,10],
  #[21,0,1,0,1,3,6,6,10],
  #[35,0,0,0,1,1,6,6,10],
  #[25,0,0,1,0,3,6,6,10],
  #[37,0,1,0,0,1,6,6,10],
  #[25,1,1,0,1,2,6,5,8],
  #[39,1,0,0,1,0,5,6,10],
  #[29,1,0,1,0,2,6,3,4],
  #[41,1,1,0,0,0,3,6,10],
  #[34,0,0,0,0,2,6,6,10],
  #[22,1,0,0,1,3,6,5,8],
  #[33,0,1,0,2,0,5,6,10],
  #[24,1,1,0,0,3,6,6,10],
  #[38,1,0,0,0,1,6,6,10],
  #[28,0,0,2,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 18 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

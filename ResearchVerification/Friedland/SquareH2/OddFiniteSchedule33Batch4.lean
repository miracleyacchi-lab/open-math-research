import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w49 : Array (Array ℕ) := #[#[55,0,0,0,0,0,1,6,12],
  #[19,0,1,1,0,2,6,2,2],
  #[35,1,0,0,0,0,2,5,8],
  #[30,1,0,0,1,0,5,6,10],
  #[27,0,0,1,0,1,6,6,10],
  #[23,1,0,0,0,2,6,6,10],
  #[19,1,0,0,1,2,6,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[29,0,1,0,1,0,5,5,8],
  #[24,0,1,0,2,0,5,6,10],
  #[22,0,1,0,0,2,6,6,10],
  #[18,0,1,0,1,2,6,3,4],
  #[30,2,1,0,0,0,3,6,10],
  #[31,0,0,0,0,1,6,6,10],
  #[26,0,0,0,1,1,6,6,10],
  #[23,0,0,0,2,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 16 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w50 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,4,8],
  #[30,0,0,2,0,0,4,5,8],
  #[28,0,0,0,2,0,5,6,10],
  #[24,0,1,0,1,1,6,6,10],
  #[22,0,0,1,0,2,6,6,10],
  #[17,1,1,0,1,2,6,3,4],
  #[35,0,1,0,0,0,3,5,8],
  #[31,1,0,0,1,0,5,6,10],
  #[27,1,1,0,0,1,6,6,10],
  #[24,0,0,2,0,1,6,6,10],
  #[22,0,0,0,2,1,6,6,10],
  #[19,0,1,0,1,2,6,2,2],
  #[34,2,0,0,0,0,2,5,8],
  #[33,0,0,0,1,0,5,6,10],
  #[29,0,1,0,0,1,6,6,10],
  #[26,1,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 16 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w51 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,6,12],
  #[24,0,1,0,0,2,6,6,10],
  #[20,0,1,0,2,1,6,6,10],
  #[19,0,1,0,1,2,6,6,10],
  #[19,0,1,0,0,3,6,3,4],
  #[36,0,1,0,0,0,3,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[31,0,1,0,1,0,5,6,10],
  #[30,0,1,0,0,1,6,5,8],
  #[26,0,1,0,2,0,5,6,10],
  #[25,0,1,0,1,1,6,6,10],
  #[24,0,1,0,0,2,6,6,10],
  #[20,0,1,0,2,1,6,6,10],
  #[19,0,1,0,1,2,6,6,10],
  #[19,0,1,0,0,3,6,3,4],
  #[37,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 16 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,3,6],
  #[33,2,1,0,0,0,3,4,6],
  #[32,2,0,1,0,0,4,5,8],
  #[33,1,0,0,1,0,5,5,8],
  #[30,1,1,0,1,0,5,6,10],
  #[30,2,0,0,0,1,6,5,8],
  #[30,0,0,0,2,0,5,5,8],
  #[27,0,1,0,2,0,5,6,10],
  #[27,1,0,0,1,1,6,6,10],
  #[24,1,1,0,1,1,6,6,10],
  #[24,2,0,0,0,2,6,6,10],
  #[24,0,0,0,2,1,6,6,10],
  #[21,0,1,0,2,1,6,6,10],
  #[21,1,0,0,1,2,6,6,10],
  #[18,1,1,0,1,2,6,6,10],
  #[19,2,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 16 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

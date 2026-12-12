import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w49 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,12],
  #[22,1,1,0,1,1,6,5,8],
  #[12,0,0,3,3,0,5,5,8],
  #[26,0,1,1,1,0,5,5,8],
  #[17,0,0,3,2,0,5,4,6],
  #[31,0,1,1,0,0,4,5,8],
  #[21,0,0,3,1,0,5,5,8],
  #[13,1,0,1,4,0,5,4,6],
  #[26,0,0,3,0,0,4,5,8],
  #[18,1,0,1,3,0,5,4,6],
  #[30,2,0,1,0,0,4,5,8],
  #[22,1,0,1,2,0,5,5,8],
  #[15,0,0,1,4,0,5,5,8],
  #[29,1,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 14 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w50 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,3,6],
  #[36,0,1,0,0,0,3,5,8],
  #[27,1,0,0,2,0,5,5,8],
  #[18,0,1,1,3,0,5,4,6],
  #[31,2,0,1,0,0,4,5,8],
  #[25,0,0,1,2,0,5,5,8],
  #[15,1,1,0,4,0,5,5,8],
  #[31,0,1,0,1,0,5,5,8],
  #[22,1,0,0,3,0,5,5,8],
  #[13,0,1,1,4,0,5,4,6],
  #[27,0,0,3,0,0,4,5,8],
  #[21,0,0,1,3,0,5,3,4],
  #[32,2,1,0,0,0,3,5,8],
  #[27,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 14 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w51 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[27,0,1,1,0,1,6,5,8],
  #[21,0,0,0,4,0,5,4,6],
  #[36,0,0,1,0,0,4,5,8],
  #[27,0,0,2,1,0,5,5,8],
  #[19,0,0,3,2,0,5,3,4],
  #[35,1,1,0,0,0,3,5,8],
  #[30,0,0,0,2,0,5,5,8],
  #[22,0,0,1,3,0,5,2,2],
  #[36,2,0,0,0,0,2,4,6],
  #[28,0,0,3,0,0,4,5,8],
  #[21,1,1,0,3,0,5,1,1],
  #[40,0,0,0,0,0,1,5,8],
  #[32,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 14 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,6,12],
  #[20,2,0,0,0,3,6,5,8],
  #[36,0,0,0,1,0,5,5,8],
  #[26,1,1,0,2,0,5,5,8],
  #[20,0,0,3,2,0,5,2,2],
  #[39,1,0,0,0,0,2,4,6],
  #[30,0,1,2,0,0,4,5,8],
  #[24,0,1,1,2,0,5,5,8],
  #[19,0,1,0,4,0,5,4,6],
  #[37,0,0,1,0,0,4,5,8],
  #[31,0,0,0,2,0,5,5,8],
  #[21,1,1,0,3,0,5,5,8],
  #[15,0,0,3,3,0,5,5,8],
  #[35,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 14 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

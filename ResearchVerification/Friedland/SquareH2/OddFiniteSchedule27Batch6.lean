import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w51 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,6,12],
  #[29,1,0,1,0,1,6,5,8],
  #[31,0,0,0,2,0,5,4,6],
  #[29,0,0,3,0,0,4,5,8],
  #[32,0,0,1,1,0,5,5,8],
  #[31,1,1,0,1,0,5,4,6],
  #[33,0,0,2,0,0,4,5,8],
  #[36,0,0,0,1,0,5,4,6],
  #[33,2,0,1,0,0,4,4,6],
  #[37,0,0,1,0,0,4,3,4],
  #[36,1,1,0,0,0,3,2,2],
  #[37,2,0,0,0,0,2,1,1],
  #[41,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 13 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,6,12],
  #[24,0,0,0,0,3,6,5,8],
  #[20,1,0,0,4,0,5,5,8],
  #[21,1,0,1,3,0,5,5,8],
  #[24,0,1,0,3,0,5,5,8],
  #[25,0,1,1,2,0,5,5,8],
  #[26,0,1,2,1,0,5,5,8],
  #[30,1,0,0,2,0,5,5,8],
  #[31,1,0,1,1,0,5,5,8],
  #[34,0,1,0,1,0,5,4,6],
  #[35,0,1,1,0,0,4,3,4],
  #[35,2,1,0,0,0,3,2,2],
  #[40,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 13 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[33,2,0,0,0,1,6,5,8],
  #[36,1,0,0,1,0,5,3,4],
  #[35,2,1,0,0,0,3,5,8],
  #[16,1,0,0,5,0,5,5,8],
  #[17,0,1,2,3,0,5,5,8],
  #[21,0,1,1,3,0,5,5,8],
  #[25,0,1,0,3,0,5,5,8],
  #[27,1,0,1,2,0,5,5,8],
  #[31,1,0,0,2,0,5,4,6],
  #[32,0,1,2,0,0,4,4,6],
  #[36,0,1,1,0,0,4,3,4],
  #[40,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 13 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27

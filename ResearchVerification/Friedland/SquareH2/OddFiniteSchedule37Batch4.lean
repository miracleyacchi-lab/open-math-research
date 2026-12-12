import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w53 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,6,12],
  #[21,0,1,1,0,2,6,6,10],
  #[28,0,0,0,0,2,6,6,10],
  #[30,0,0,1,0,1,6,4,6],
  #[32,0,0,2,0,0,4,3,4],
  #[36,0,1,0,0,0,3,6,10],
  #[20,1,0,0,0,3,6,6,10],
  #[22,1,0,1,0,2,6,6,10],
  #[26,0,1,0,1,1,6,6,10],
  #[29,1,1,0,0,1,6,5,8],
  #[35,0,0,0,1,0,5,2,2],
  #[37,1,0,0,0,0,2,6,10],
  #[18,1,1,0,1,2,6,6,10],
  #[24,0,0,0,2,1,6,6,10],
  #[27,1,0,0,1,1,6,6,10],
  #[30,2,0,0,0,1,6,4,6],
  #[31,2,0,1,0,0,4,6,10],
  #[20,0,0,1,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 18 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w54 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,4,8],
  #[33,0,1,1,0,0,4,6,10],
  #[19,0,0,0,2,2,6,6,10],
  #[22,0,1,0,2,1,6,6,10],
  #[28,1,0,0,1,1,6,5,8],
  #[31,1,1,0,1,0,5,2,2],
  #[36,2,0,0,0,0,2,6,10],
  #[21,0,1,0,1,2,6,6,10],
  #[27,1,0,0,0,2,6,6,10],
  #[30,1,1,0,0,1,6,4,6],
  #[34,1,0,1,0,0,4,6,10],
  #[20,0,1,0,0,3,6,6,10],
  #[25,0,0,1,0,2,6,6,10],
  #[28,0,1,1,0,1,6,4,6],
  #[32,0,0,2,0,0,4,6,10],
  #[16,0,1,0,2,2,6,6,10],
  #[22,1,0,0,1,2,6,6,10],
  #[26,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 18 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w55 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,6,12],
  #[26,2,0,0,0,2,6,6,10],
  #[32,2,0,0,0,1,6,2,2],
  #[37,2,0,0,0,0,2,6,10],
  #[23,1,0,0,1,2,6,6,10],
  #[29,1,0,0,1,1,6,5,8],
  #[34,1,0,0,1,0,5,6,10],
  #[20,0,0,0,2,2,6,6,10],
  #[26,0,0,0,2,1,6,5,8],
  #[32,0,0,0,2,0,5,3,4],
  #[34,2,1,0,0,0,3,6,10],
  #[20,1,1,0,1,2,6,6,10],
  #[26,1,1,0,1,1,6,5,8],
  #[31,1,1,0,1,0,5,6,10],
  #[17,0,1,0,2,2,6,6,10],
  #[23,0,1,0,2,1,6,5,8],
  #[29,0,1,0,2,0,5,4,6],
  #[34,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 18 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[18,0,1,1,0,3,6,6,10],
  #[27,0,0,0,2,1,6,6,10],
  #[34,1,0,0,0,1,6,6,10],
  #[19,1,0,1,0,3,6,6,10],
  #[28,0,1,0,0,2,6,5,8],
  #[32,1,1,0,1,0,5,6,10],
  #[21,0,0,0,2,2,6,6,10],
  #[29,1,0,0,0,2,6,4,6],
  #[34,0,0,2,0,0,4,6,10],
  #[22,0,1,0,0,3,6,6,10],
  #[27,1,1,0,1,1,6,5,8],
  #[37,0,0,0,1,0,5,6,10],
  #[23,1,0,0,0,3,6,6,10],
  #[29,0,0,2,0,1,6,4,6],
  #[34,2,0,1,0,0,4,6,10],
  #[21,1,1,0,1,2,6,6,10],
  #[33,0,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 18 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

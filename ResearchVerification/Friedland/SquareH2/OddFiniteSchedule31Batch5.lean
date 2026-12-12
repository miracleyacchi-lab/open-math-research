import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w51 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,6,12],
  #[26,0,1,0,1,1,6,5,8],
  #[31,0,1,0,1,0,5,6,10],
  #[19,0,1,0,0,3,6,6,10],
  #[25,0,1,0,0,2,6,6,10],
  #[31,0,1,0,0,1,6,3,4],
  #[36,0,1,0,0,0,3,6,10],
  #[21,0,1,0,2,1,6,5,8],
  #[27,0,1,0,2,0,5,4,6],
  #[31,2,0,1,0,0,4,6,10],
  #[20,0,1,0,1,2,6,6,10],
  #[26,0,1,0,1,1,6,5,8],
  #[31,0,1,0,1,0,5,6,10],
  #[19,0,1,0,0,3,6,6,10],
  #[26,0,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 15 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,6,12],
  #[19,0,0,0,2,2,6,6,10],
  #[25,2,0,0,0,2,6,5,8],
  #[30,1,1,0,1,0,5,6,10],
  #[19,2,0,0,0,3,6,6,10],
  #[25,1,1,0,1,1,6,5,8],
  #[33,1,0,0,1,0,5,6,10],
  #[19,1,1,0,1,2,6,6,10],
  #[28,1,0,0,1,1,6,4,6],
  #[32,2,0,1,0,0,4,6,10],
  #[22,1,0,0,1,2,6,5,8],
  #[28,0,1,0,2,0,5,3,4],
  #[33,2,1,0,0,0,3,6,10],
  #[22,0,1,0,2,1,6,5,8],
  #[32,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 15 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,6,12],
  #[31,0,0,1,0,1,6,6,10],
  #[18,1,0,1,0,3,6,6,10],
  #[28,1,0,0,0,2,6,5,8],
  #[36,0,0,0,1,0,5,6,10],
  #[23,1,0,0,1,2,6,5,8],
  #[31,0,0,0,2,0,5,6,10],
  #[20,0,0,1,0,3,6,6,10],
  #[30,0,0,0,0,2,6,4,6],
  #[34,0,1,1,0,0,4,6,10],
  #[25,0,0,0,1,2,6,6,10],
  #[30,1,1,0,0,1,6,6,10],
  #[20,0,0,0,2,2,6,6,10],
  #[26,1,1,0,1,1,6,4,6],
  #[35,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 15 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w54 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[25,0,0,0,0,3,6,6,10],
  #[30,1,0,1,0,1,6,6,10],
  #[19,1,0,1,0,3,6,6,10],
  #[27,1,1,0,1,1,6,4,6],
  #[38,0,0,1,0,0,4,6,10],
  #[27,0,0,1,0,2,6,5,8],
  #[34,0,1,0,1,0,5,6,10],
  #[23,0,1,0,1,2,6,5,8],
  #[32,0,0,0,2,0,5,6,10],
  #[21,0,0,0,2,2,6,6,10],
  #[29,0,0,2,0,1,6,3,4],
  #[37,1,1,0,0,0,3,6,10],
  #[26,1,1,0,0,2,6,5,8],
  #[36,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 15 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

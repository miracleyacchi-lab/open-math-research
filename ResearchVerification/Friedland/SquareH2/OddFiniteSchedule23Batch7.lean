import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w58 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[30,0,1,0,2,1,6,5,8],
  #[24,1,1,0,4,0,5,5,8],
  #[24,0,0,0,5,0,5,4,6],
  #[10,2,0,9,0,0,4,3,4],
  #[42,2,1,0,0,0,3,5,8],
  #[42,1,0,0,1,0,5,5,8],
  #[38,1,0,1,1,0,5,5,8],
  #[36,0,1,0,2,0,5,5,8],
  #[32,0,1,1,2,0,5,5,8],
  #[29,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 11 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w59 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,4,8],
  #[42,2,0,1,0,0,4,5,8],
  #[42,0,1,0,1,0,5,4,6],
  #[38,0,0,3,0,0,4,5,8],
  #[37,0,1,0,2,0,5,5,8],
  #[33,0,0,3,1,0,5,5,8],
  #[32,0,1,0,3,0,5,5,8],
  #[28,0,0,3,2,0,5,5,8],
  #[27,0,1,0,4,0,5,5,8],
  #[23,0,0,3,3,0,5,5,8],
  #[23,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 11 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,6,12],
  #[37,2,0,0,0,2,6,5,8],
  #[35,0,1,0,3,0,5,5,8],
  #[33,1,1,0,3,0,5,5,8],
  #[32,0,1,2,2,0,5,5,8],
  #[34,0,0,1,3,0,5,5,8],
  #[32,1,0,1,3,0,5,5,8],
  #[31,0,0,3,2,0,5,5,8],
  #[31,0,1,1,3,0,5,5,8],
  #[33,0,0,0,4,0,5,5,8],
  #[32,1,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 11 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w63 : Array (Array ℕ) := #[#[81,0,0,0,0,0,1,1,2],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1],
  #[54,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 11 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

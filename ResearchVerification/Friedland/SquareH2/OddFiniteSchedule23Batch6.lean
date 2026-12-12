import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w52 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,6,12],
  #[26,0,0,0,0,3,6,4,6],
  #[37,1,0,1,0,0,4,5,8],
  #[33,0,0,0,2,0,5,4,6],
  #[20,0,1,5,0,0,4,4,6],
  #[11,1,1,7,0,0,4,4,6],
  #[35,2,0,1,0,0,4,5,8],
  #[31,1,0,0,2,0,5,4,6],
  #[18,1,1,5,0,0,4,4,6],
  #[9,2,1,7,0,0,4,4,6],
  #[37,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 11 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,6,12],
  #[35,0,1,0,0,1,6,5,8],
  #[29,0,0,0,3,0,5,4,6],
  #[17,0,0,7,0,0,4,2,2],
  #[40,2,0,0,0,0,2,5,8],
  #[34,1,1,0,1,0,5,5,8],
  #[30,0,0,1,2,0,5,4,6],
  #[16,2,0,6,0,0,4,4,6],
  #[9,2,0,8,0,0,4,5,8],
  #[39,0,0,0,1,0,5,5,8],
  #[32,0,0,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 11 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w54 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[26,0,1,0,1,2,6,2,2],
  #[43,1,0,0,0,0,2,4,6],
  #[37,0,0,2,0,0,4,5,8],
  #[32,0,1,0,2,0,5,4,6],
  #[20,1,1,5,0,0,4,4,6],
  #[15,0,1,7,0,0,4,3,4],
  #[42,0,1,0,0,0,3,5,8],
  #[35,1,1,0,1,0,5,5,8],
  #[29,0,1,2,1,0,5,5,8],
  #[27,0,0,1,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_54 : Valid 11 54 (by decide) w54 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w57 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,5,10],
  #[41,1,0,0,1,0,5,4,6],
  #[36,0,0,3,0,0,4,5,8],
  #[32,0,1,2,1,0,5,5,8],
  #[30,0,0,2,2,0,5,5,8],
  #[26,0,1,1,3,0,5,5,8],
  #[24,0,0,1,4,0,5,4,6],
  #[10,2,1,8,0,0,4,3,4],
  #[43,1,1,0,0,0,3,5,8],
  #[41,1,0,0,1,0,5,4,6],
  #[37,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 11 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

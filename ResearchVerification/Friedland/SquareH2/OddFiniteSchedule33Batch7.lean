import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w61 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,6,12],
  #[23,0,0,2,0,3,6,6,10],
  #[33,0,0,0,2,1,6,5,8],
  #[40,0,1,0,1,0,5,6,10],
  #[27,0,0,1,0,3,6,6,10],
  #[33,1,1,0,1,1,6,4,6],
  #[42,1,0,1,0,0,4,6,10],
  #[31,0,0,0,0,3,6,5,8],
  #[36,0,1,0,2,0,5,2,2],
  #[46,1,0,0,0,0,2,6,10],
  #[30,0,1,1,0,2,6,6,10],
  #[38,2,0,0,0,1,6,6,10],
  #[26,0,0,0,1,3,6,6,10],
  #[34,0,1,0,0,2,6,5,8],
  #[41,1,0,0,1,0,5,6,10],
  #[27,1,1,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 16 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[74,0,0,0,0,0,1,6,12],
  #[36,0,1,1,0,1,6,6,10],
  #[26,0,0,0,0,4,6,6,10],
  #[34,0,0,0,2,1,6,5,8],
  #[44,0,0,0,1,0,5,6,10],
  #[30,1,0,0,0,3,6,6,10],
  #[39,0,0,1,0,1,6,6,10],
  #[24,0,0,2,0,3,6,6,10],
  #[34,2,0,0,0,2,6,4,6],
  #[43,1,0,1,0,0,4,6,10],
  #[30,0,1,0,1,2,6,6,10],
  #[40,0,1,0,0,1,6,6,10],
  #[25,0,1,1,0,3,6,6,10],
  #[34,1,1,0,1,1,6,3,4],
  #[44,1,1,0,0,0,3,6,10],
  #[34,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 16 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w63 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,6,12],
  #[29,0,0,1,0,3,6,5,8],
  #[37,0,1,0,2,0,5,6,10],
  #[25,0,0,2,0,3,6,6,10],
  #[35,1,1,0,1,1,6,2,2],
  #[48,1,0,0,0,0,2,6,10],
  #[35,0,0,0,2,1,6,4,6],
  #[44,1,0,1,0,0,4,6,10],
  #[32,1,0,0,1,2,6,5,8],
  #[42,0,1,0,1,0,5,6,10],
  #[29,2,0,0,0,3,6,6,10],
  #[39,1,1,0,0,1,6,6,10],
  #[26,0,1,0,2,2,6,6,10],
  #[39,0,0,0,1,1,6,6,10],
  #[23,1,1,0,1,3,6,6,10],
  #[38,1,0,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 16 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w64 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,6,12],
  #[41,2,0,0,0,1,6,6,10],
  #[29,1,1,0,0,3,6,6,10],
  #[42,0,1,0,0,1,6,6,10],
  #[30,0,0,0,2,2,6,6,10],
  #[40,1,1,0,0,1,6,6,10],
  #[30,0,0,1,0,3,6,5,8],
  #[41,0,0,0,2,0,5,6,10],
  #[28,1,0,1,0,3,6,6,10],
  #[41,0,0,1,0,1,6,6,10],
  #[27,0,1,0,2,2,6,6,10],
  #[39,1,0,1,0,1,6,6,10],
  #[27,0,1,1,0,3,6,5,8],
  #[38,0,1,0,2,0,5,6,10],
  #[29,0,0,0,1,3,6,6,10],
  #[40,0,1,1,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_64 : Valid 16 64 (by decide) w64 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

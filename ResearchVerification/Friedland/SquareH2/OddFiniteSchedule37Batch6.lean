import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w61 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,4,8],
  #[43,0,0,1,0,0,4,6,10],
  #[35,0,0,0,0,2,6,6,10],
  #[23,0,1,1,0,3,6,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[28,0,0,2,0,2,6,4,6],
  #[43,0,0,1,0,0,4,6,10],
  #[35,0,0,0,0,2,6,6,10],
  #[23,0,1,1,0,3,6,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[28,0,0,2,0,2,6,4,6],
  #[43,0,0,1,0,0,4,6,10],
  #[35,0,0,0,0,2,6,6,10],
  #[23,0,1,1,0,3,6,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[28,0,0,2,0,2,6,4,6],
  #[43,0,0,1,0,0,4,6,10],
  #[36,0,0,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 18 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,6,12],
  #[32,2,0,0,0,2,6,6,10],
  #[24,0,1,0,2,2,6,5,8],
  #[40,0,1,0,1,0,5,6,10],
  #[31,1,1,0,0,2,6,6,10],
  #[26,0,0,0,1,3,6,6,10],
  #[42,0,0,0,0,1,6,6,10],
  #[32,0,0,1,0,2,6,6,10],
  #[23,0,0,2,0,3,6,6,10],
  #[38,2,0,0,0,1,6,6,10],
  #[29,0,1,0,2,1,6,6,10],
  #[21,1,1,0,1,3,6,6,10],
  #[37,1,1,0,0,1,6,6,10],
  #[31,0,0,0,1,2,6,6,10],
  #[23,1,0,0,0,4,6,6,10],
  #[38,0,0,1,0,1,6,6,10],
  #[29,0,0,2,0,2,6,2,2],
  #[45,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 18 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w63 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[24,0,1,0,1,3,6,5,8],
  #[39,1,1,0,1,0,5,6,10],
  #[33,2,0,0,0,2,6,6,10],
  #[28,0,0,0,2,2,6,4,6],
  #[45,0,0,1,0,0,4,6,10],
  #[36,0,1,1,0,1,6,6,10],
  #[29,0,0,2,0,2,6,6,10],
  #[26,0,0,0,0,4,6,6,10],
  #[41,1,0,0,0,1,6,6,10],
  #[32,1,1,0,0,2,6,6,10],
  #[26,1,0,1,0,3,6,4,6],
  #[41,2,0,1,0,0,4,6,10],
  #[36,1,0,0,1,1,6,6,10],
  #[28,1,1,0,1,2,6,1,1],
  #[49,0,0,0,0,0,1,6,10],
  #[40,0,1,0,0,1,6,6,10],
  #[35,0,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 18 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w64 : Array (Array ℕ) := #[#[75,0,0,0,0,0,1,6,12],
  #[37,0,1,1,0,1,6,6,10],
  #[33,0,0,0,1,2,6,6,10],
  #[26,1,0,0,1,3,6,4,6],
  #[43,0,1,1,0,0,4,6,10],
  #[39,0,0,0,1,1,6,6,10],
  #[31,1,0,0,1,2,6,6,10],
  #[25,0,0,2,0,3,6,5,8],
  #[45,0,0,0,1,0,5,6,10],
  #[37,1,0,0,1,1,6,6,10],
  #[30,0,0,2,0,2,6,6,10],
  #[25,0,1,0,1,3,6,5,8],
  #[43,1,0,0,1,0,5,6,10],
  #[36,0,0,2,0,1,6,6,10],
  #[30,0,1,0,1,2,6,6,10],
  #[23,1,1,0,1,3,6,4,6],
  #[42,0,0,2,0,0,4,6,10],
  #[37,0,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_64 : Valid 18 64 (by decide) w64 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

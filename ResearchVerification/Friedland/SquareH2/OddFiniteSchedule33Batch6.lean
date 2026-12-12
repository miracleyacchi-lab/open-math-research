import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w57 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,4,8],
  #[37,0,0,2,0,0,4,2,2],
  #[42,1,0,0,0,0,2,6,10],
  #[25,1,0,0,0,3,6,6,10],
  #[29,0,0,0,2,1,6,6,10],
  #[32,0,1,1,0,1,6,5,8],
  #[37,0,1,0,1,0,5,2,2],
  #[40,2,0,0,0,0,2,6,10],
  #[23,2,0,0,0,3,6,6,10],
  #[29,0,0,1,0,2,6,6,10],
  #[34,0,0,0,1,1,6,5,8],
  #[35,1,1,0,1,0,5,3,4],
  #[41,0,1,0,0,0,3,6,10],
  #[24,0,1,0,0,3,6,6,10],
  #[27,1,0,1,0,2,6,6,10],
  #[33,1,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 16 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w58 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,6,12],
  #[30,0,0,1,0,2,6,6,10],
  #[34,1,0,1,0,1,6,4,6],
  #[37,2,0,1,0,0,4,6,10],
  #[24,0,0,1,0,3,6,6,10],
  #[28,1,0,1,0,2,6,5,8],
  #[33,0,1,0,2,0,5,4,6],
  #[38,0,1,1,0,0,4,6,10],
  #[22,1,0,1,0,3,6,6,10],
  #[27,0,1,0,2,1,6,6,10],
  #[33,0,1,1,0,1,6,5,8],
  #[40,0,0,0,1,0,5,6,10],
  #[21,0,1,0,2,2,6,6,10],
  #[27,0,1,1,0,2,6,6,10],
  #[35,0,0,0,1,1,6,5,8],
  #[40,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_58 : Valid 16 58 (by decide) w58 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w59 : Array (Array ℕ) := #[#[70,0,0,0,0,0,1,3,6],
  #[39,2,1,0,0,0,3,6,10],
  #[25,2,0,0,0,3,6,6,10],
  #[33,1,0,0,0,2,6,6,10],
  #[40,0,0,0,0,1,6,6,10],
  #[21,0,0,2,0,3,6,6,10],
  #[28,1,0,0,1,2,6,6,10],
  #[36,0,0,0,1,1,6,4,6],
  #[39,0,1,1,0,0,4,6,10],
  #[25,0,0,1,0,3,6,6,10],
  #[31,0,0,0,2,1,6,6,10],
  #[36,1,1,0,0,1,6,3,4],
  #[43,0,1,0,0,0,3,6,10],
  #[29,0,0,0,0,3,6,6,10],
  #[31,1,1,0,1,1,6,5,8],
  #[39,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 16 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w60 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,6,12],
  #[34,1,0,0,0,2,6,4,6],
  #[39,0,0,2,0,0,4,6,10],
  #[24,1,0,1,0,3,6,6,10],
  #[33,0,1,0,0,2,6,5,8],
  #[37,1,1,0,1,0,5,6,10],
  #[23,0,1,1,0,3,6,6,10],
  #[32,0,0,0,2,1,6,6,10],
  #[39,1,0,0,0,1,6,6,10],
  #[23,1,0,0,1,3,6,6,10],
  #[30,1,0,1,0,2,6,6,10],
  #[38,0,1,0,0,1,6,6,10],
  #[22,0,1,0,1,3,6,6,10],
  #[29,0,1,1,0,2,6,5,8],
  #[38,0,0,0,2,0,5,2,2],
  #[46,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 16 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

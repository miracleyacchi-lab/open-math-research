import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w59 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,4,8],
  #[39,0,1,1,0,0,4,6,10],
  #[40,0,0,0,0,1,6,6,10],
  #[36,0,0,1,0,1,6,6,10],
  #[32,0,0,2,0,1,6,6,10],
  #[31,0,1,0,0,2,6,6,10],
  #[27,0,1,1,0,2,6,6,10],
  #[28,0,0,0,0,3,6,6,10],
  #[24,0,0,1,0,3,6,6,10],
  #[21,0,0,2,0,3,6,3,4],
  #[39,2,1,0,0,0,3,5,8],
  #[39,1,0,0,1,0,5,6,10],
  #[36,2,0,0,0,1,6,5,8],
  #[33,0,1,0,2,0,5,6,10],
  #[30,1,1,0,1,1,6,6,10],
  #[30,0,0,0,2,1,6,6,10],
  #[28,1,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 17 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w60 : Array (Array ℕ) := #[#[70,0,0,0,0,0,1,6,12],
  #[30,1,1,0,0,2,6,6,10],
  #[29,1,0,1,0,2,6,6,10],
  #[30,0,0,0,1,2,6,6,10],
  #[27,0,1,0,1,2,6,6,10],
  #[27,1,0,0,0,3,6,6,10],
  #[24,1,1,0,0,3,6,6,10],
  #[23,1,0,1,0,3,6,6,10],
  #[24,0,0,0,1,3,6,6,10],
  #[22,0,1,0,1,3,6,2,2],
  #[43,2,0,0,0,0,2,3,4],
  #[40,2,1,0,0,0,3,4,6],
  #[39,2,0,1,0,0,4,5,8],
  #[40,1,0,0,1,0,5,5,8],
  #[37,1,1,0,1,0,5,6,10],
  #[37,2,0,0,0,1,6,5,8],
  #[38,0,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 17 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w61 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,1,2],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[48,0,0,0,0,0,1,1,1],
  #[49,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 17 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[35,0,1,0,1,1,6,6,10],
  #[36,1,0,0,1,1,6,6,10],
  #[36,0,1,1,0,1,6,6,10],
  #[37,1,0,1,0,1,6,5,8],
  #[39,0,0,0,2,0,5,6,10],
  #[40,0,1,0,0,1,6,6,10],
  #[41,1,0,0,0,1,6,5,8],
  #[39,1,1,0,1,0,5,4,6],
  #[41,0,0,2,0,0,4,5,8],
  #[44,0,0,0,1,0,5,4,6],
  #[41,2,0,1,0,0,4,4,6],
  #[45,0,0,1,0,0,4,3,4],
  #[44,1,1,0,0,0,3,2,2],
  #[44,2,0,0,0,0,2,6,10],
  #[23,1,0,0,0,4,6,6,10],
  #[22,1,1,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 17 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

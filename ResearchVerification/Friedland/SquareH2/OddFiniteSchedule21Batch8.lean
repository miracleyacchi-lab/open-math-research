import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w69 : Array (Array ℕ) := #[#[90,0,0,0,0,0,1,5,10],
  #[27,0,0,1,6,0,5,4,6],
  #[33,0,0,7,0,0,4,4,6],
  #[48,0,0,3,0,0,4,4,6],
  #[17,2,0,10,0,0,4,4,6],
  #[33,2,0,6,0,0,4,4,6],
  #[48,2,0,2,0,0,4,4,6],
  #[20,1,1,9,0,0,4,4,6],
  #[36,1,1,5,0,0,4,5,8],
  #[56,0,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 10 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w72 : Array (Array ℕ) := #[#[95,0,0,0,0,0,1,6,12],
  #[48,1,1,0,1,1,6,2,2],
  #[61,1,0,0,0,0,2,4,6],
  #[32,2,0,7,0,0,4,5,8],
  #[54,0,0,1,1,0,5,4,6],
  #[21,2,1,9,0,0,4,4,6],
  #[42,1,0,5,0,0,4,3,4],
  #[60,0,1,0,0,0,3,4,6],
  #[31,1,1,7,0,0,4,4,6],
  #[52,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_72 : Valid 10 72 (by decide) w72 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w75 : Array (Array ℕ) := #[#[99,0,0,0,0,0,1,6,12],
  #[40,0,1,0,0,4,6,4,6],
  #[44,1,0,5,0,0,4,4,6],
  #[17,1,0,12,0,0,4,4,6],
  #[36,2,1,6,0,0,4,4,6],
  #[59,0,1,1,0,0,4,4,6],
  #[32,0,1,8,0,0,4,5,8],
  #[54,0,1,1,1,0,5,4,6],
  #[25,1,0,10,0,0,4,4,6],
  #[44,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 10 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w80 : Array (Array ℕ) := #[#[107,0,0,0,0,0,1,6,12],
  #[61,0,0,1,0,1,6,4,6],
  #[30,1,0,10,0,0,4,5,8],
  #[58,0,0,2,1,0,5,4,6],
  #[28,2,0,10,0,0,4,5,8],
  #[58,0,1,0,2,0,5,4,6],
  #[29,0,1,10,0,0,4,5,8],
  #[56,1,1,0,2,0,5,4,6],
  #[27,1,1,10,0,0,4,5,8],
  #[56,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_80 : Valid 10 80 (by decide) w80 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

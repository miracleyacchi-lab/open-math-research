import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w45 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[19,1,0,0,1,1,6,6,10],
  #[13,0,1,0,1,2,6,6,10],
  #[24,1,0,0,0,1,6,6,10],
  #[18,0,1,0,0,2,6,4,6],
  #[28,0,0,1,0,0,4,5,8],
  #[19,0,1,0,2,0,5,6,10],
  #[16,0,0,0,1,2,6,5,8],
  #[24,0,1,0,1,0,5,6,10],
  #[21,0,0,0,0,2,6,3,4],
  #[29,0,1,0,0,0,3,5,8],
  #[22,0,0,0,2,0,5,6,10],
  #[15,1,0,1,0,2,6,5,8],
  #[27,0,0,0,1,0,5,6,10],
  #[18,0,0,2,0,1,6,6,10],
  #[11,1,1,0,1,2,6,6,10],
  #[22,2,0,0,0,1,6,6,10],
  #[17,1,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 18 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w46 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,6,12],
  #[12,1,1,0,1,2,6,5,8],
  #[25,0,1,0,1,0,5,6,10],
  #[19,0,0,2,0,1,6,6,10],
  #[15,1,0,0,1,2,6,5,8],
  #[28,0,0,0,1,0,5,6,10],
  #[20,0,1,1,0,1,6,6,10],
  #[15,0,1,0,2,1,6,4,6],
  #[27,1,0,1,0,0,4,6,10],
  #[23,0,0,1,0,1,6,6,10],
  #[18,0,0,0,2,1,6,3,4],
  #[28,1,1,0,0,0,3,6,10],
  #[24,0,1,0,0,1,6,6,10],
  #[18,2,0,0,0,2,6,2,2],
  #[31,1,0,0,0,0,2,6,10],
  #[27,0,0,0,0,1,6,6,10],
  #[17,1,1,0,1,1,6,6,10],
  #[15,0,1,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 18 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w47 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[24,2,0,0,0,1,6,6,10],
  #[20,0,1,0,1,1,6,6,10],
  #[16,0,1,1,0,2,6,3,4],
  #[29,1,1,0,0,0,3,6,10],
  #[28,0,0,0,0,1,6,6,10],
  #[21,1,0,0,1,1,6,6,10],
  #[17,1,0,1,0,2,6,2,2],
  #[30,2,0,0,0,0,2,5,8],
  #[26,0,1,0,1,0,5,6,10],
  #[21,0,1,1,0,1,6,6,10],
  #[18,0,0,0,2,1,6,6,10],
  #[15,1,0,0,0,3,6,5,8],
  #[27,1,0,0,1,0,5,6,10],
  #[22,1,0,1,0,1,6,6,10],
  #[19,0,1,0,0,2,6,6,10],
  #[13,1,1,0,1,2,6,4,6],
  #[28,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 18 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,6,12],
  #[19,0,0,1,0,2,6,6,10],
  #[14,1,1,0,1,2,6,3,4],
  #[28,2,1,0,0,0,3,5,8],
  #[27,0,1,0,1,0,5,6,10],
  #[25,0,0,1,0,1,6,6,10],
  #[19,1,1,0,1,1,6,6,10],
  #[17,1,0,1,0,2,6,6,10],
  #[18,0,0,0,0,3,6,4,6],
  #[31,0,0,1,0,0,4,5,8],
  #[25,1,1,0,1,0,5,6,10],
  #[23,1,0,1,0,1,6,6,10],
  #[23,0,0,0,0,2,6,6,10],
  #[16,0,1,0,2,1,6,6,10],
  #[16,1,0,0,0,3,6,4,6],
  #[29,1,0,1,0,0,4,6,10],
  #[29,0,0,0,0,1,6,5,8],
  #[23,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 18 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

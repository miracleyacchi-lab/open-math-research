import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w45 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[16,1,0,0,1,2,6,5,8],
  #[20,1,1,0,2,0,5,4,6],
  #[28,1,0,1,0,0,4,5,8],
  #[15,1,1,0,3,0,5,5,8],
  #[23,1,0,1,1,0,5,5,8],
  #[10,1,1,0,4,0,5,5,8],
  #[19,1,0,1,2,0,5,5,8],
  #[29,0,0,0,1,0,5,5,8],
  #[14,1,0,1,3,0,5,5,8],
  #[25,0,0,0,2,0,5,3,4],
  #[31,0,1,0,0,0,3,5,8],
  #[20,0,0,0,3,0,5,5,8],
  #[27,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 14 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w46 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,6,12],
  #[29,0,0,0,0,1,6,5,8],
  #[16,0,0,0,4,0,5,5,8],
  #[26,0,0,0,2,0,5,1,1],
  #[35,0,0,0,0,0,1,5,8],
  #[20,0,1,2,1,0,5,3,4],
  #[28,2,1,0,0,0,3,5,8],
  #[21,0,0,0,3,0,5,5,8],
  #[30,0,0,0,1,0,5,5,8],
  #[15,0,1,2,2,0,5,4,6],
  #[24,0,1,2,0,0,4,5,8],
  #[16,0,0,0,4,0,5,5,8],
  #[26,0,0,0,2,0,5,1,1],
  #[36,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 14 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w47 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,12],
  #[21,0,0,0,2,1,6,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[16,0,1,2,2,0,5,4,6],
  #[28,0,0,2,0,0,4,5,8],
  #[17,0,1,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 14 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,8],
  #[29,2,0,1,0,0,4,5,8],
  #[21,0,1,1,2,0,5,3,4],
  #[34,0,1,0,0,0,3,5,8],
  #[22,1,1,0,2,0,5,5,8],
  #[12,0,1,2,3,0,5,5,8],
  #[25,0,1,1,1,0,5,5,8],
  #[18,0,0,0,4,0,5,5,8],
  #[27,1,1,0,1,0,5,5,8],
  #[17,0,1,2,2,0,5,4,6],
  #[30,0,1,1,0,0,4,5,8],
  #[23,0,0,0,3,0,5,3,4],
  #[32,1,1,0,0,0,3,5,8],
  #[23,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 14 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

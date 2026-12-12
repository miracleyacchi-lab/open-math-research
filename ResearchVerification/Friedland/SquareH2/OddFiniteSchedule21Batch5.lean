import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w43 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,5,10],
  #[15,0,1,2,2,0,5,2,2],
  #[31,2,0,0,0,0,2,4,6],
  #[24,2,1,1,0,0,4,4,6],
  #[19,2,0,3,0,0,4,4,6],
  #[12,2,1,4,0,0,4,4,6],
  #[8,2,0,6,0,0,4,3,4],
  #[28,2,1,0,0,0,3,4,6],
  #[23,2,0,2,0,0,4,4,6],
  #[17,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 10 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,4,8],
  #[28,0,0,2,0,0,4,4,6],
  #[20,2,0,3,0,0,4,4,6],
  #[15,1,1,4,0,0,4,4,6],
  #[13,0,0,6,0,0,4,2,2],
  #[34,1,0,0,0,0,2,4,6],
  #[29,0,1,1,0,0,4,4,6],
  #[21,2,1,2,0,0,4,4,6],
  #[18,1,0,4,0,0,4,4,6],
  #[14,0,1,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 10 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w47 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,5,10],
  #[22,0,1,1,2,0,5,4,6],
  #[16,0,1,5,0,0,4,4,6],
  #[13,1,0,6,0,0,4,4,6],
  #[8,2,1,6,0,0,4,4,6],
  #[9,0,1,7,0,0,4,3,4],
  #[36,0,1,0,0,0,3,4,6],
  #[33,1,0,1,0,0,4,4,6],
  #[28,2,1,1,0,0,4,4,6],
  #[29,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 10 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[60,0,0,0,0,0,1,3,6],
  #[33,2,1,0,0,0,3,4,6],
  #[32,2,0,1,0,0,4,4,6],
  #[29,2,1,1,0,0,4,4,6],
  #[28,2,0,2,0,0,4,4,6],
  #[25,2,1,2,0,0,4,4,6],
  #[24,2,0,3,0,0,4,4,6],
  #[21,2,1,3,0,0,4,4,6],
  #[20,2,0,4,0,0,4,4,6],
  #[18,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 10 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w39 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,2,4],
  #[29,1,0,0,0,0,2,4,6],
  #[19,2,0,2,0,0,4,4,6],
  #[13,0,1,4,0,0,4,2,2],
  #[27,2,0,0,0,0,2,4,6],
  #[20,0,1,2,0,0,4,4,6],
  #[11,1,1,4,0,0,4,3,4],
  #[28,0,1,0,0,0,3,4,6],
  #[18,1,1,2,0,0,4,4,6],
  #[10,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 10 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[23,0,1,0,0,1,6,4,6],
  #[13,0,0,5,0,0,4,3,4],
  #[29,0,1,0,0,0,3,4,6],
  #[21,0,1,2,0,0,4,4,6],
  #[14,0,1,4,0,0,4,1,1],
  #[32,0,0,0,0,0,1,4,6],
  #[24,0,0,2,0,0,4,4,6],
  #[16,0,0,4,0,0,4,4,6],
  #[10,0,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 10 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w41 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,5,10],
  #[13,1,0,1,3,0,5,4,6],
  #[25,2,0,1,0,0,4,4,6],
  #[19,1,0,3,0,0,4,4,6],
  #[14,0,0,5,0,0,4,2,2],
  #[31,1,0,0,0,0,2,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[14,2,1,3,0,0,4,4,6],
  #[9,1,1,5,0,0,4,3,4],
  #[27,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 10 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[28,0,0,0,0,1,6,4,6],
  #[16,1,0,4,0,0,4,4,6],
  #[8,2,1,5,0,0,4,3,4],
  #[29,1,1,0,0,0,3,4,6],
  #[22,2,0,2,0,0,4,4,6],
  #[18,0,0,4,0,0,4,4,6],
  #[10,1,1,5,0,0,4,3,4],
  #[31,0,1,0,0,0,3,4,6],
  #[25,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 10 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

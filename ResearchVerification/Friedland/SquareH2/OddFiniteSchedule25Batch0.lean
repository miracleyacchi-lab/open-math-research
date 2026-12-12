import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w25 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[2,0,5,0,0,0,3,3,4],
  #[0,2,5,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[13,2,0,0,0,0,2,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[5,6,0,0,0,0,2,2,2],
  #[1,8,0,0,0,0,2,3,4],
  #[6,1,3,0,0,0,3,3,4],
  #[5,0,4,0,0,0,3,3,4],
  #[1,2,4,0,0,0,3,3,4],
  #[1,1,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 12 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w26 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,1,2],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[18,0,0,0,0,0,1,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 12 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w27 : Array (Array ℕ) := #[#[28,0,0,0,0,0,1,5,10],
  #[14,0,0,0,1,0,5,4,6],
  #[11,2,0,1,0,0,4,4,6],
  #[15,0,0,1,0,0,4,3,4],
  #[14,1,1,0,0,0,3,2,2],
  #[15,2,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,4,6],
  #[3,0,0,4,0,0,4,4,6],
  #[2,1,1,3,0,0,4,4,6],
  #[3,2,0,3,0,0,4,4,6],
  #[7,0,0,3,0,0,4,4,6],
  #[7,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 12 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w28 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,5,10],
  #[10,0,0,0,2,0,5,4,6],
  #[9,0,1,2,0,0,4,4,6],
  #[11,1,1,1,0,0,4,3,4],
  #[12,2,1,0,0,0,3,4,6],
  #[1,0,1,4,0,0,4,4,6],
  #[3,1,1,3,0,0,4,4,6],
  #[5,2,1,2,0,0,4,4,6],
  #[12,0,0,2,0,0,4,4,6],
  #[14,1,0,1,0,0,4,2,2],
  #[15,2,0,0,0,0,2,4,6],
  #[6,0,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 12 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

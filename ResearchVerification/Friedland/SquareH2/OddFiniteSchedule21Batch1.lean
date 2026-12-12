import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w27 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,4,8],
  #[3,1,0,4,0,0,4,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 10 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w28 : Array (Array ℕ) := #[#[31,0,0,0,0,0,1,2,4],
  #[3,9,0,0,0,0,2,2,2],
  #[9,6,0,0,0,0,2,2,2],
  #[15,3,0,0,0,0,2,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 10 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,3,6],
  #[1,0,7,0,0,0,3,3,4],
  #[5,1,5,0,0,0,3,2,2],
  #[0,11,0,0,0,0,2,2,2],
  #[10,6,0,0,0,0,2,2,2],
  #[20,1,0,0,0,0,2,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1],
  #[22,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 10 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[34,0,0,0,0,0,1,2,4],
  #[15,4,0,0,0,0,2,1,1],
  #[22,0,0,0,0,0,1,3,4],
  #[0,1,7,0,0,0,3,3,4],
  #[8,0,5,0,0,0,3,2,2],
  #[7,8,0,0,0,0,2,2,2],
  #[20,1,0,0,0,0,2,3,4],
  #[0,0,8,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,3,4],
  #[1,1,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 10 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

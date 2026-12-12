import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w28 : Array (Array ℕ) := #[#[32,0,0,0,0,0,1,2,4],
  #[11,5,0,0,0,0,2,3,4],
  #[3,2,5,0,0,0,3,2,2],
  #[17,2,0,0,0,0,2,3,4],
  #[6,2,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,3,4],
  #[10,0,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,3,4],
  #[11,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_28 : Valid 9 28 (by decide) w28 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w29 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,3,6],
  #[4,2,5,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,2,2],
  #[0,11,0,0,0,0,2,3,4],
  #[0,1,7,0,0,0,3,2,2],
  #[12,5,0,0,0,0,2,3,4],
  #[6,1,5,0,0,0,3,1,1],
  #[22,0,0,0,0,0,1,2,2],
  #[2,11,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_29 : Valid 9 29 (by decide) w29 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w30 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,2,4],
  #[21,1,0,0,0,0,2,3,4],
  #[10,2,3,0,0,0,3,3,4],
  #[3,0,7,0,0,0,3,2,2],
  #[19,2,0,0,0,0,2,3,4],
  #[11,0,4,0,0,0,3,3,4],
  #[1,1,7,0,0,0,3,3,4],
  #[20,0,1,0,0,0,3,3,4],
  #[11,1,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 9 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w31 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,3,6],
  #[8,2,4,0,0,0,3,3,4],
  #[0,2,7,0,0,0,3,2,2],
  #[20,2,0,0,0,0,2,2,2],
  #[2,11,0,0,0,0,2,3,4],
  #[3,2,6,0,0,0,3,1,1],
  #[24,0,0,0,0,0,1,2,2],
  #[6,9,0,0,0,0,2,3,4],
  #[8,0,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 9 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w38 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,12],
  #[17,0,1,1,0,1,6,4,6],
  #[19,0,1,2,0,0,4,4,6],
  #[25,0,0,1,0,0,4,4,6],
  #[5,1,1,5,0,0,4,4,6],
  #[12,1,0,4,0,0,4,4,6],
  #[17,1,1,2,0,0,4,4,6],
  #[23,1,0,1,0,0,4,4,6],
  #[3,2,1,5,0,0,4,4,6],
  #[10,2,0,4,0,0,4,4,6],
  #[16,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 11 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w39 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,3,6],
  #[27,0,1,0,0,0,3,4,6],
  #[11,0,0,5,0,0,4,4,6],
  #[17,1,0,3,0,0,4,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[15,0,0,4,0,0,4,4,6],
  #[21,1,0,2,0,0,4,2,2],
  #[26,2,0,0,0,0,2,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[20,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 11 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,5,10],
  #[22,0,0,0,2,0,5,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[16,2,0,3,0,0,4,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[16,2,0,3,0,0,4,4,6],
  #[25,1,0,1,0,0,4,4,6],
  #[9,0,1,5,0,0,4,4,6],
  #[17,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 11 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w41 : Array (Array ℕ) := #[#[48,0,0,0,0,0,1,6,12],
  #[14,0,1,0,2,1,6,4,6],
  #[14,2,1,3,0,0,4,4,6],
  #[24,2,0,1,0,0,4,4,6],
  #[10,0,1,5,0,0,4,4,6],
  #[21,0,0,3,0,0,4,3,4],
  #[29,0,1,0,0,0,3,4,6],
  #[12,1,1,4,0,0,4,4,6],
  #[22,1,0,2,0,0,4,4,6],
  #[5,2,0,6,0,0,4,4,6],
  #[15,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 11 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

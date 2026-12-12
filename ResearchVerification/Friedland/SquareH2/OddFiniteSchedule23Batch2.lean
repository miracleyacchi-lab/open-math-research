import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w34 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,6,12],
  #[10,2,0,0,0,2,6,4,6],
  #[4,1,0,5,0,0,4,4,6],
  #[6,0,0,5,0,0,4,4,6],
  #[3,2,1,4,0,0,4,4,6],
  #[5,1,1,4,0,0,4,4,6],
  #[7,0,1,4,0,0,4,4,6],
  #[6,2,0,4,0,0,4,4,6],
  #[8,1,0,4,0,0,4,4,6],
  #[10,0,0,4,0,0,4,4,6],
  #[8,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 11 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w35 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,10],
  #[19,0,1,0,1,0,5,4,6],
  #[18,1,1,1,0,0,4,4,6],
  #[21,1,0,1,0,0,4,3,4],
  #[22,1,1,0,0,0,3,2,2],
  #[24,1,0,0,0,0,2,4,6],
  #[3,2,0,5,0,0,4,4,6],
  #[4,2,1,4,0,0,4,4,6],
  #[7,2,0,4,0,0,4,4,6],
  #[8,2,1,3,0,0,4,4,6],
  #[12,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 11 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,12],
  #[14,0,1,0,1,1,6,4,6],
  #[9,2,1,3,0,0,4,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[18,1,0,2,0,0,4,4,6],
  #[20,2,0,1,0,0,4,3,4],
  #[24,0,1,0,0,0,3,4,6],
  #[5,0,1,5,0,0,4,4,6],
  #[7,1,1,4,0,0,4,4,6],
  #[9,2,1,3,0,0,4,4,6],
  #[17,0,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 11 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w37 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,4,8],
  #[21,2,0,1,0,0,4,2,2],
  #[26,1,0,0,0,0,2,4,6],
  #[9,0,0,5,0,0,4,4,6],
  #[10,2,1,3,0,0,4,4,6],
  #[16,1,1,2,0,0,4,4,6],
  #[22,0,1,1,0,0,4,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[7,1,0,5,0,0,4,4,6],
  #[13,0,0,4,0,0,4,4,6],
  #[15,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 11 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

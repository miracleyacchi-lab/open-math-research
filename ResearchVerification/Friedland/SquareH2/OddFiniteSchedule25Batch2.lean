import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w33 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,10],
  #[12,0,1,0,2,0,5,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[10,0,1,3,0,0,4,3,4],
  #[19,1,1,0,0,0,3,4,6],
  #[11,1,0,3,0,0,4,2,2],
  #[20,2,0,0,0,0,2,4,6],
  #[9,2,1,2,0,0,4,4,6],
  #[1,2,0,5,0,0,4,4,6],
  #[13,0,1,2,0,0,4,4,6],
  #[5,0,0,5,0,0,4,4,6],
  #[15,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 12 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,3,6],
  #[22,0,1,0,0,0,3,4,6],
  #[12,1,1,2,0,0,4,4,6],
  #[3,2,1,4,0,0,4,4,6],
  #[18,0,1,1,0,0,4,4,6],
  #[9,1,1,3,0,0,4,2,2],
  #[21,2,0,0,0,0,2,4,6],
  #[14,0,1,2,0,0,4,4,6],
  #[5,1,1,4,0,0,4,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[11,0,1,3,0,0,4,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 12 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w35 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,12],
  #[16,2,0,0,0,1,6,4,6],
  #[6,1,1,4,0,0,4,3,4],
  #[19,2,1,0,0,0,3,4,6],
  #[13,1,1,2,0,0,4,4,6],
  #[8,0,1,4,0,0,4,3,4],
  #[21,1,1,0,0,0,3,4,6],
  #[15,0,1,2,0,0,4,4,6],
  #[7,2,0,4,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[14,2,0,2,0,0,4,4,6],
  #[10,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 12 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,12],
  #[14,1,0,0,0,2,6,3,4],
  #[20,2,1,0,0,0,3,4,6],
  #[15,2,0,2,0,0,4,4,6],
  #[8,2,1,3,0,0,4,4,6],
  #[4,2,0,5,0,0,4,4,6],
  #[23,0,0,1,0,0,4,4,6],
  #[16,0,1,2,0,0,4,4,6],
  #[11,0,0,4,0,0,4,4,6],
  #[5,0,1,5,0,0,4,4,6],
  #[21,1,0,1,0,0,4,4,6],
  #[16,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 12 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

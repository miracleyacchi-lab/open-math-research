import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w31 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,3,6],
  #[5,2,5,0,0,0,3,2,2],
  #[8,8,0,0,0,0,2,1,1],
  #[23,0,0,0,0,0,1,3,4],
  #[3,0,7,0,0,0,3,2,2],
  #[0,12,0,0,0,0,2,2,2],
  #[17,3,0,0,0,0,2,3,4],
  #[0,0,8,0,0,0,3,3,4],
  #[9,0,5,0,0,0,3,2,2],
  #[13,6,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_31 : Valid 10 31 (by decide) w31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w32 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,5,10],
  #[10,0,0,0,3,0,5,4,6],
  #[11,1,0,3,0,0,4,4,6],
  #[16,2,0,1,0,0,4,4,6],
  #[4,1,1,4,0,0,4,4,6],
  #[10,2,1,2,0,0,4,4,6],
  #[20,0,0,1,0,0,4,4,6],
  #[5,2,0,4,0,0,4,4,6],
  #[14,0,1,2,0,0,4,3,4],
  #[21,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 10 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,10],
  #[17,0,1,0,1,0,5,4,6],
  #[2,2,0,5,0,0,4,4,6],
  #[12,1,0,3,0,0,4,4,6],
  #[21,0,0,1,0,0,4,4,6],
  #[8,1,0,4,0,0,4,4,6],
  #[17,0,0,2,0,0,4,4,6],
  #[4,1,0,5,0,0,4,4,6],
  #[14,0,0,3,0,0,4,3,4],
  #[20,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 10 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,5,10],
  #[11,1,0,1,2,0,5,4,6],
  #[18,0,0,2,0,0,4,4,6],
  #[7,0,0,5,0,0,4,4,6],
  #[16,0,1,2,0,0,4,1,1],
  #[26,0,0,0,0,0,1,4,6],
  #[15,0,0,3,0,0,4,3,4],
  #[23,0,1,0,0,0,3,4,6],
  #[12,0,1,3,0,0,4,4,6],
  #[24,0,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 10 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

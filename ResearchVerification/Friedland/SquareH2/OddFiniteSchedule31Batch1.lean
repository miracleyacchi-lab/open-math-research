import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w35 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,3,6],
  #[19,1,1,0,0,0,3,5,8],
  #[8,0,1,1,2,0,5,5,8],
  #[15,0,0,0,2,0,5,5,8],
  #[18,1,0,0,1,0,5,2,2],
  #[20,2,0,0,0,0,2,5,8],
  #[9,1,0,1,2,0,5,4,6],
  #[13,0,0,3,0,0,4,4,6],
  #[17,0,1,1,0,0,4,5,8],
  #[5,1,1,0,3,0,5,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[16,0,0,1,1,0,5,4,6],
  #[18,1,0,1,0,0,4,5,8],
  #[7,0,0,2,2,0,5,5,8],
  #[13,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 15 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,6,12],
  #[16,2,0,0,0,1,6,3,4],
  #[18,2,1,0,0,0,3,5,8],
  #[9,0,0,3,1,0,5,5,8],
  #[17,0,0,1,1,0,5,3,4],
  #[20,1,1,0,0,0,3,5,8],
  #[10,1,0,1,2,0,5,4,6],
  #[15,0,1,2,0,0,4,3,4],
  #[22,0,1,0,0,0,3,5,8],
  #[12,0,0,1,2,0,5,5,8],
  #[16,1,1,0,1,0,5,2,2],
  #[21,2,0,0,0,0,2,5,8],
  #[10,0,1,2,1,0,5,5,8],
  #[18,0,1,0,1,0,5,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 15 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w37 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,12],
  #[15,0,0,0,0,2,6,5,8],
  #[16,1,1,0,1,0,5,5,8],
  #[7,1,1,0,3,0,5,4,6],
  #[15,0,0,3,0,0,4,2,2],
  #[22,2,0,0,0,0,2,5,8],
  #[14,0,0,2,1,0,5,4,6],
  #[22,0,0,1,0,0,4,5,8],
  #[13,0,0,1,2,0,5,5,8],
  #[21,0,0,0,1,0,5,5,8],
  #[12,0,0,0,3,0,5,5,8],
  #[16,1,1,0,1,0,5,5,8],
  #[7,1,1,0,3,0,5,4,6],
  #[15,0,0,3,0,0,4,2,2],
  #[24,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 15 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,8],
  #[20,0,1,1,0,0,4,5,8],
  #[12,1,0,1,2,0,5,4,6],
  #[19,2,0,1,0,0,4,5,8],
  #[14,0,0,1,2,0,5,4,6],
  #[21,1,0,1,0,0,4,5,8],
  #[12,0,1,2,1,0,5,4,6],
  #[23,0,0,1,0,0,4,5,8],
  #[13,1,1,0,2,0,5,3,4],
  #[20,2,1,0,0,0,3,5,8],
  #[15,0,1,0,2,0,5,3,4],
  #[22,1,1,0,0,0,3,5,8],
  #[15,0,0,2,1,0,5,3,4],
  #[24,0,1,0,0,0,3,5,8],
  #[17,1,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 15 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

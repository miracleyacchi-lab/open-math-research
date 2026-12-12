import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w37 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,3,6],
  #[23,0,1,0,0,0,3,3,4],
  #[19,2,1,0,0,0,3,4,6],
  #[20,1,0,1,0,0,4,4,6],
  #[19,0,1,1,0,0,4,5,8],
  #[19,1,0,0,1,0,5,5,8],
  #[18,0,1,0,1,0,5,4,6],
  #[15,0,1,2,0,0,4,5,8],
  #[15,1,0,1,1,0,5,5,8],
  #[14,0,1,1,1,0,5,5,8],
  #[14,1,0,0,2,0,5,5,8],
  #[13,0,1,0,2,0,5,5,8],
  #[10,0,1,2,1,0,5,5,8],
  #[10,1,0,1,2,0,5,5,8],
  #[9,0,1,1,2,0,5,5,8],
  #[11,1,0,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 16 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,6,12],
  #[17,2,0,0,0,1,6,5,8],
  #[18,0,0,1,1,0,5,4,6],
  #[16,0,1,2,0,0,4,5,8],
  #[17,1,1,0,1,0,5,5,8],
  #[19,0,1,0,1,0,5,4,6],
  #[19,0,0,2,0,0,4,5,8],
  #[20,1,0,0,1,0,5,5,8],
  #[22,0,0,0,1,0,5,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[19,2,0,1,0,0,4,4,6],
  #[21,1,0,1,0,0,4,4,6],
  #[23,0,0,1,0,0,4,3,4],
  #[20,2,1,0,0,0,3,3,4],
  #[22,1,1,0,0,0,3,3,4],
  #[25,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 16 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w39 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,12],
  #[12,2,0,0,0,2,6,5,8],
  #[11,0,0,3,1,0,5,5,8],
  #[13,1,1,0,2,0,5,5,8],
  #[18,0,0,0,2,0,5,6,10],
  #[20,1,0,0,0,1,6,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[20,2,0,1,0,0,4,3,4],
  #[23,1,1,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,5,8],
  #[8,1,1,0,3,0,5,5,8],
  #[13,0,0,0,3,0,5,5,8],
  #[14,0,0,1,2,0,5,5,8],
  #[15,0,0,2,1,0,5,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[19,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 16 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,4,8],
  #[22,0,1,1,0,0,4,2,2],
  #[24,2,0,0,0,0,2,5,8],
  #[9,1,1,0,3,0,5,5,8],
  #[13,1,0,1,2,0,5,5,8],
  #[19,0,0,0,2,0,5,5,8],
  #[21,0,1,0,1,0,5,4,6],
  #[24,0,0,1,0,0,4,5,8],
  #[7,0,0,3,2,0,5,5,8],
  #[12,1,0,0,3,0,5,5,8],
  #[14,1,1,0,2,0,5,6,10],
  #[19,2,0,0,0,1,6,5,8],
  #[24,0,0,0,1,0,5,3,4],
  #[25,0,1,0,0,0,3,5,8],
  #[8,0,1,2,2,0,5,5,8],
  #[13,0,0,3,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 16 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

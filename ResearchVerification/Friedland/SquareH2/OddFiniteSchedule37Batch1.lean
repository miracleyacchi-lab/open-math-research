import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w41 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,6],
  #[23,1,1,0,0,0,3,6,10],
  #[14,0,1,0,0,2,6,6,10],
  #[17,1,0,1,0,1,6,5,8],
  #[21,1,0,0,1,0,5,6,10],
  #[12,0,0,0,1,2,6,6,10],
  #[13,1,1,0,1,1,6,6,10],
  #[20,0,1,0,0,1,6,4,6],
  #[22,1,0,1,0,0,4,6,10],
  #[13,0,0,1,0,2,6,6,10],
  #[18,0,0,0,1,1,6,5,8],
  #[19,1,1,0,1,0,5,3,4],
  #[25,0,1,0,0,0,3,6,10],
  #[13,2,0,0,0,2,6,6,10],
  #[19,0,0,1,0,1,6,5,8],
  #[23,0,0,0,1,0,5,6,10],
  #[10,0,1,1,0,2,6,6,10],
  #[16,0,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 18 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,6,12],
  #[19,1,1,0,0,1,6,3,4],
  #[24,1,1,0,0,0,3,6,10],
  #[18,0,0,0,0,2,6,6,10],
  #[23,0,0,0,0,1,6,6,10],
  #[11,1,0,0,1,2,6,6,10],
  #[17,1,0,0,1,1,6,5,8],
  #[22,1,0,0,1,0,5,6,10],
  #[12,1,0,1,0,2,6,6,10],
  #[18,1,0,1,0,1,6,4,6],
  #[23,1,0,1,0,0,4,6,10],
  #[15,0,1,0,0,2,6,6,10],
  #[21,0,1,0,0,1,6,3,4],
  #[26,0,1,0,0,0,3,6,10],
  #[14,1,1,0,1,1,6,5,8],
  #[19,1,1,0,1,0,5,6,10],
  #[13,0,0,0,1,2,6,6,10],
  #[20,0,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 18 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w43 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,12],
  #[15,0,0,0,2,1,6,6,10],
  #[22,1,0,0,0,1,6,6,10],
  #[12,0,1,1,0,2,6,5,8],
  #[21,0,0,0,2,0,5,2,2],
  #[28,1,0,0,0,0,2,6,10],
  #[18,0,1,1,0,1,6,3,4],
  #[23,2,1,0,0,0,3,6,10],
  #[17,0,1,0,1,1,6,4,6],
  #[23,0,1,1,0,0,4,6,10],
  #[15,2,0,0,0,2,6,5,8],
  #[22,0,1,0,1,0,5,6,10],
  #[15,0,0,1,0,2,6,6,10],
  #[20,2,0,0,0,1,6,6,10],
  #[14,0,0,0,1,2,6,6,10],
  #[21,0,0,1,0,1,6,2,2],
  #[26,2,0,0,0,0,2,6,10],
  #[21,0,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 18 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,4,8],
  #[24,0,1,1,0,0,4,6,10],
  #[16,1,1,0,1,1,6,4,6],
  #[27,0,0,1,0,0,4,6,10],
  #[19,1,0,0,1,1,6,3,4],
  #[28,0,1,0,0,0,3,5,8],
  #[18,0,1,0,2,0,5,6,10],
  #[12,0,1,0,1,2,6,5,8],
  #[21,0,0,0,2,0,5,6,10],
  #[15,0,0,0,1,2,6,6,10],
  #[21,2,0,0,0,1,6,6,10],
  #[14,1,0,1,0,2,6,5,8],
  #[21,1,1,0,1,0,5,6,10],
  #[15,1,1,0,0,2,6,5,8],
  #[24,1,0,0,1,0,5,6,10],
  #[18,1,0,0,0,2,6,4,6],
  #[23,2,0,1,0,0,4,6,10],
  #[19,0,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 18 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

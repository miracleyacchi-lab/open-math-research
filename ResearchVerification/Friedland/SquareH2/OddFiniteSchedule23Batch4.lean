import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,6,12],
  #[25,1,0,0,0,1,6,4,6],
  #[5,1,1,6,0,0,4,4,6],
  #[15,2,1,3,0,0,4,4,6],
  #[29,0,0,1,0,0,4,4,6],
  #[14,0,0,5,0,0,4,4,6],
  #[23,1,0,2,0,0,4,4,6],
  #[8,1,0,6,0,0,4,4,6],
  #[18,2,0,3,0,0,4,3,4],
  #[30,0,1,0,0,0,3,4,6],
  #[16,0,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 11 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w43 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,6,12],
  #[19,0,0,0,2,1,6,4,6],
  #[21,1,1,2,0,0,4,4,6],
  #[8,0,1,6,0,0,4,4,6],
  #[19,2,0,3,0,0,4,2,2],
  #[32,1,0,0,0,0,2,4,6],
  #[19,0,0,4,0,0,4,3,4],
  #[27,2,1,0,0,0,3,4,6],
  #[14,1,1,4,0,0,4,4,6],
  #[27,0,1,1,0,0,4,4,6],
  #[12,2,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_43 : Valid 11 43 (by decide) w43 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w44 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,4,8],
  #[27,0,0,2,0,0,4,4,6],
  #[11,1,1,5,0,0,4,4,6],
  #[25,1,0,2,0,0,4,4,6],
  #[9,2,1,5,0,0,4,4,6],
  #[23,2,0,2,0,0,4,4,6],
  #[12,0,0,6,0,0,4,4,6],
  #[24,0,1,2,0,0,4,4,6],
  #[10,1,0,6,0,0,4,4,6],
  #[22,1,1,2,0,0,4,4,6],
  #[9,2,0,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_44 : Valid 11 44 (by decide) w44 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,6,12],
  #[21,2,0,0,0,2,6,4,6],
  #[29,0,1,1,0,0,4,4,6],
  #[17,0,0,5,0,0,4,4,6],
  #[30,1,0,1,0,0,4,4,6],
  #[16,1,1,4,0,0,4,3,4],
  #[29,2,1,0,0,0,3,4,6],
  #[17,2,0,4,0,0,4,3,4],
  #[33,0,1,0,0,0,3,4,6],
  #[21,0,0,4,0,0,4,2,2],
  #[35,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 11 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

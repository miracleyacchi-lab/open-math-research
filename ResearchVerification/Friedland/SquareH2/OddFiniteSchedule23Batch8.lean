import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w66 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,6,12],
  #[43,0,0,2,0,1,6,5,8],
  #[44,0,1,0,2,0,5,5,8],
  #[45,0,1,1,1,0,5,4,6],
  #[46,0,1,2,0,0,4,5,8],
  #[50,1,0,0,1,0,5,4,6],
  #[51,1,0,1,0,0,4,3,4],
  #[53,0,1,0,0,0,3,5,8],
  #[22,1,1,0,6,0,5,5,8],
  #[27,0,0,0,6,0,5,5,8],
  #[29,0,0,1,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 11 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w69 : Array (Array ℕ) := #[#[89,0,0,0,0,0,1,6,12],
  #[35,1,0,0,1,3,6,5,8],
  #[33,0,0,3,3,0,5,5,8],
  #[40,0,0,0,4,0,5,5,8],
  #[42,0,0,2,2,0,5,5,8],
  #[45,1,1,0,2,0,5,5,8],
  #[51,0,0,1,1,0,5,4,6],
  #[52,2,0,1,0,0,4,1,1],
  #[59,0,0,0,0,0,1,5,8],
  #[30,0,0,0,6,0,5,5,8],
  #[33,0,0,2,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 11 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w70 : Array (Array ℕ) := #[#[91,0,0,0,0,0,1,6,12],
  #[51,0,0,1,0,1,6,4,6],
  #[53,0,0,2,0,0,4,3,4],
  #[57,0,1,0,0,0,3,5,8],
  #[28,0,1,0,6,0,5,5,8],
  #[31,1,1,0,5,0,5,5,8],
  #[35,0,1,2,3,0,5,5,8],
  #[42,0,0,1,3,0,5,5,8],
  #[45,1,0,1,2,0,5,4,6],
  #[49,0,0,3,0,0,4,4,6],
  #[54,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 11 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w73 : Array (Array ℕ) := #[#[95,0,0,0,0,0,1,6,12],
  #[39,0,1,0,2,2,6,5,8],
  #[44,0,0,0,4,0,5,5,8],
  #[48,1,0,1,2,0,5,5,8],
  #[54,1,1,0,1,0,5,2,2],
  #[61,1,0,0,0,0,2,5,8],
  #[34,0,0,0,6,0,5,5,8],
  #[38,1,0,1,4,0,5,5,8],
  #[44,1,1,0,3,0,5,5,8],
  #[52,1,0,0,2,0,5,4,6],
  #[56,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_73 : Valid 11 73 (by decide) w73 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

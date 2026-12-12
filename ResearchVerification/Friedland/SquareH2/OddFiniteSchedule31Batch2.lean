import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w39 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,6,12],
  #[16,0,1,1,0,1,6,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[16,0,0,3,0,0,4,5,8],
  #[9,1,1,0,3,0,5,4,6],
  #[20,0,0,2,0,0,4,5,8],
  #[12,0,0,3,1,0,5,4,6],
  #[24,0,0,1,0,0,4,5,8],
  #[16,0,0,2,1,0,5,1,1],
  #[28,0,0,0,0,0,1,5,8],
  #[19,0,0,1,1,0,5,5,8],
  #[11,0,0,2,2,0,5,5,8],
  #[23,0,0,0,1,0,5,5,8],
  #[15,0,0,1,2,0,5,3,4],
  #[24,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 15 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,1,2],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[21,0,1,0,1,0,5,5,8],
  #[16,0,0,1,2,0,5,1,1],
  #[29,0,0,0,0,0,1,5,8],
  #[23,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 15 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w41 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,6,12],
  #[20,2,0,0,0,1,6,5,8],
  #[13,0,0,3,1,0,5,5,8],
  #[9,0,1,1,3,0,5,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[18,1,0,0,2,0,5,5,8],
  #[13,0,0,2,2,0,5,3,4],
  #[27,0,1,0,0,0,3,5,8],
  #[20,1,1,0,1,0,5,5,8],
  #[14,0,1,2,1,0,5,5,8],
  #[12,0,0,1,3,0,5,4,6],
  #[24,1,0,1,0,0,4,4,6],
  #[18,0,0,3,0,0,4,5,8],
  #[13,0,1,1,2,0,5,5,8],
  #[12,0,0,0,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 15 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,6,12],
  #[15,1,1,0,0,2,6,2,2],
  #[27,2,0,0,0,0,2,5,8],
  #[24,1,0,0,1,0,5,5,8],
  #[21,0,0,0,2,0,5,5,8],
  #[14,0,1,1,2,0,5,5,8],
  #[10,0,0,3,2,0,5,4,6],
  #[27,0,0,1,0,0,4,4,6],
  #[20,0,1,2,0,0,4,5,8],
  #[16,1,1,0,2,0,5,5,8],
  #[14,0,1,0,3,0,5,2,2],
  #[29,1,0,0,0,0,2,5,8],
  #[26,0,0,0,1,0,5,5,8],
  #[19,0,1,1,1,0,5,5,8],
  #[15,0,0,3,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 15 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

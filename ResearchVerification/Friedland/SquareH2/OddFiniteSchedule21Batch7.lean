import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w57 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[41,1,0,0,0,1,6,4,6],
  #[41,2,0,1,0,0,4,1,1],
  #[48,0,0,0,0,0,1,4,6],
  #[17,0,0,8,0,0,4,4,6],
  #[20,1,1,6,0,0,4,4,6],
  #[25,2,0,5,0,0,4,4,6],
  #[33,0,0,4,0,0,4,4,6],
  #[36,1,1,2,0,0,4,4,6],
  #[41,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 10 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w60 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,6,12],
  #[33,1,0,0,1,2,6,4,6],
  #[29,2,1,4,0,0,4,4,6],
  #[37,2,1,2,0,0,4,3,4],
  #[44,2,1,0,0,0,3,4,6],
  #[15,1,1,8,0,0,4,4,6],
  #[23,1,1,6,0,0,4,4,6],
  #[31,1,1,4,0,0,4,4,6],
  #[39,1,1,2,0,0,4,3,4],
  #[47,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 10 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w63 : Array (Array ℕ) := #[#[82,0,0,0,0,0,1,4,8],
  #[48,1,0,1,0,0,4,4,6],
  #[16,2,1,8,0,0,4,4,6],
  #[29,1,0,6,0,0,4,4,6],
  #[40,0,1,3,0,0,4,3,4],
  #[47,2,1,0,0,0,3,4,6],
  #[20,0,1,8,0,0,4,4,6],
  #[28,2,1,5,0,0,4,4,6],
  #[41,1,0,3,0,0,4,3,4],
  #[52,0,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 10 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w66 : Array (Array ℕ) := #[#[86,0,0,0,0,0,1,6,12],
  #[42,0,0,0,2,1,6,4,6],
  #[46,0,1,2,0,0,4,4,6],
  #[18,0,0,10,0,0,4,4,6],
  #[29,1,1,6,0,0,4,4,6],
  #[42,2,0,3,0,0,4,1,1],
  #[57,0,0,0,0,0,1,4,6],
  #[27,0,1,7,0,0,4,4,6],
  #[40,1,0,4,0,0,4,3,4],
  #[51,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 10 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

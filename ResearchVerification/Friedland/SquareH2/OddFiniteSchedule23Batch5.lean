import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w46 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,4,8],
  #[29,2,0,1,0,0,4,4,6],
  #[17,1,1,4,0,0,4,3,4],
  #[34,0,1,0,0,0,3,4,6],
  #[18,2,1,3,0,0,4,4,6],
  #[8,1,0,7,0,0,4,4,6],
  #[25,0,0,3,0,0,4,4,6],
  #[10,2,0,6,0,0,4,5,8],
  #[29,0,1,0,1,0,5,4,6],
  #[15,0,1,5,0,0,4,4,6],
  #[30,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 11 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w47 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,6,12],
  #[23,1,1,0,1,1,6,2,2],
  #[34,2,0,0,0,0,2,4,6],
  #[23,0,1,3,0,0,4,4,6],
  #[10,1,1,6,0,0,4,5,8],
  #[30,0,1,0,1,0,5,4,6],
  #[15,2,0,5,0,0,4,3,4],
  #[31,2,1,0,0,0,3,4,6],
  #[22,0,0,4,0,0,4,4,6],
  #[9,1,0,7,0,0,4,5,8],
  #[30,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_47 : Valid 11 47 (by decide) w47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,3,6],
  #[34,1,1,0,0,0,3,4,6],
  #[22,1,1,3,0,0,4,4,6],
  #[11,1,1,6,0,0,4,5,8],
  #[32,1,0,0,1,0,5,4,6],
  #[16,2,1,4,0,0,4,4,6],
  #[5,2,1,7,0,0,4,4,6],
  #[27,0,0,3,0,0,4,4,6],
  #[16,0,0,6,0,0,4,4,6],
  #[33,1,0,1,0,0,4,4,6],
  #[22,1,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 11 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w51 : Array (Array ℕ) := #[#[63,0,0,0,0,0,1,6,12],
  #[32,0,0,1,0,1,6,4,6],
  #[15,2,1,5,0,0,4,4,6],
  #[9,1,0,8,0,0,4,5,8],
  #[34,0,1,0,1,0,5,4,6],
  #[23,0,1,4,0,0,4,4,6],
  #[12,2,1,6,0,0,4,3,4],
  #[35,2,1,0,0,0,3,5,8],
  #[30,0,1,1,1,0,5,4,6],
  #[19,0,1,5,0,0,4,4,6],
  #[9,2,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 11 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

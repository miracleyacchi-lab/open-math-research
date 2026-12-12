import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w37 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,4,8],
  #[20,0,0,2,0,0,4,4,6],
  #[12,2,0,3,0,0,4,4,6],
  #[8,1,1,4,0,0,4,1,1],
  #[28,0,0,0,0,0,1,4,6],
  #[20,2,0,1,0,0,4,4,6],
  #[15,1,1,2,0,0,4,4,6],
  #[12,0,0,4,0,0,4,4,6],
  #[5,2,0,5,0,0,4,3,4],
  #[23,1,1,0,0,0,3,4,6],
  #[20,0,0,2,0,0,4,4,6],
  #[13,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 12 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,6,12],
  #[15,0,1,0,1,1,6,4,6],
  #[5,1,1,5,0,0,4,3,4],
  #[26,0,1,0,0,0,3,4,6],
  #[22,0,1,1,0,0,4,4,6],
  #[18,0,1,2,0,0,4,4,6],
  #[14,0,1,3,0,0,4,4,6],
  #[10,0,1,4,0,0,4,4,6],
  #[7,0,1,5,0,0,4,2,2],
  #[25,2,0,0,0,0,2,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[18,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 12 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w39 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,4,8],
  #[26,0,0,1,0,0,4,5,8],
  #[25,0,0,0,1,0,5,5,8],
  #[20,1,1,0,1,0,5,4,6],
  #[18,0,0,3,0,0,4,4,6],
  #[13,1,1,3,0,0,4,4,6],
  #[10,2,0,4,0,0,4,4,6],
  #[10,0,0,5,0,0,4,4,6],
  #[6,1,1,5,0,0,4,1,1],
  #[30,0,0,0,0,0,1,3,4],
  #[25,1,1,0,0,0,3,4,6],
  #[23,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 12 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[46,0,0,0,0,0,1,5,10],
  #[18,0,1,0,2,0,5,4,6],
  #[13,1,0,4,0,0,4,4,6],
  #[12,0,1,4,0,0,4,4,6],
  #[8,2,1,4,0,0,4,4,6],
  #[9,1,0,5,0,0,4,4,6],
  #[8,0,1,5,0,0,4,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[5,1,0,6,0,0,4,4,6],
  #[5,0,1,6,0,0,4,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[27,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 12 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w33 : Array (Array ℕ) := #[#[33,0,0,0,0,0,1,6,12],
  #[13,0,0,1,0,1,6,3,4],
  #[19,0,1,0,0,0,3,5,8],
  #[11,1,0,1,1,0,5,5,8],
  #[6,1,0,0,3,0,5,5,8],
  #[14,0,1,0,1,0,5,5,8],
  #[7,1,0,1,2,0,5,4,6],
  #[15,0,1,1,0,0,4,5,8],
  #[10,0,1,0,2,0,5,3,4],
  #[15,2,1,0,0,0,3,5,8],
  #[11,0,1,1,1,0,5,2,2],
  #[20,1,0,0,0,0,2,4,6],
  #[11,0,1,2,0,0,4,5,8],
  #[6,0,1,1,2,0,5,5,8],
  #[15,1,0,0,1,0,5,5,8],
  #[8,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 16 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,1,2],
  #[23,0,0,0,0,0,1,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[11,0,0,2,1,0,5,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[11,0,0,2,1,0,5,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[11,0,0,2,1,0,5,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[11,0,0,2,1,0,5,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[16,1,0,0,1,0,5,5,8],
  #[12,0,0,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 16 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w35 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,4,8],
  #[16,0,0,2,0,0,4,5,8],
  #[14,0,0,0,2,0,5,5,8],
  #[8,0,0,3,1,0,5,2,2],
  #[20,2,0,0,0,0,2,5,8],
  #[19,0,0,0,1,0,5,4,6],
  #[12,0,0,3,0,0,4,5,8],
  #[11,0,0,1,2,0,5,1,1],
  #[24,0,0,0,0,0,1,4,6],
  #[16,2,0,1,0,0,4,5,8],
  #[15,0,0,1,1,0,5,5,8],
  #[9,1,1,0,2,0,5,5,8],
  #[7,0,0,2,2,0,5,4,6],
  #[20,0,0,1,0,0,4,5,8],
  #[14,1,1,0,1,0,5,5,8],
  #[13,0,0,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 16 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,12],
  #[14,0,0,0,1,1,6,5,8],
  #[11,0,0,0,3,0,5,1,1],
  #[25,0,0,0,0,0,1,3,4],
  #[18,2,1,0,0,0,3,5,8],
  #[20,0,0,0,1,0,5,4,6],
  #[14,0,1,2,0,0,4,5,8],
  #[15,0,0,0,2,0,5,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[11,0,0,0,3,0,5,1,1],
  #[25,0,0,0,0,0,1,3,4],
  #[18,2,1,0,0,0,3,5,8],
  #[20,0,0,0,1,0,5,4,6],
  #[14,0,1,2,0,0,4,5,8],
  #[15,0,0,0,2,0,5,5,8],
  #[11,0,1,2,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 16 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

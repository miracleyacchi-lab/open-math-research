import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w30 : Array (Array ℕ) := #[#[36,0,0,0,0,0,1,1,2],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1],
  #[24,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_30 : Valid 8 30 (by decide) w30 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,2,4],
  #[7,10,0,0,0,0,2,2,2],
  #[15,6,0,0,0,0,2,2,2],
  #[23,2,0,0,0,0,2,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 8 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,3,6],
  #[0,2,8,0,0,0,3,3,4],
  #[7,0,7,0,0,0,3,3,4],
  #[11,1,5,0,0,0,3,2,2],
  #[6,11,0,0,0,0,2,2,2],
  #[16,6,0,0,0,0,2,2,2],
  #[26,1,0,0,0,0,2,1,1],
  #[28,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 8 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[47,0,0,0,0,0,1,3,6],
  #[9,1,7,0,0,0,3,2,2],
  #[8,12,0,0,0,0,2,2,2],
  #[27,2,0,0,0,0,2,3,4],
  #[1,2,9,0,0,0,3,3,4],
  #[12,1,6,0,0,0,3,2,2],
  #[14,9,0,0,0,0,2,1,1],
  #[32,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 8 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

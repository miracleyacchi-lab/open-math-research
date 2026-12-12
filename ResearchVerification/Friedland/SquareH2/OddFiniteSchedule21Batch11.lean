import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w143 : Array (Array ℕ) := #[#[201,0,0,0,0,0,1,5,10],
  #[124,0,0,0,2,0,5,5,8],
  #[116,0,1,0,3,0,5,5,8],
  #[110,0,0,1,4,0,5,5,8],
  #[102,0,1,1,5,0,5,5,8],
  #[96,0,0,2,6,0,5,5,8],
  #[88,0,1,2,7,0,5,5,8],
  #[82,0,0,3,8,0,5,5,8],
  #[77,1,0,0,11,0,5,5,8],
  #[70,1,1,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_143 : Valid 10 143 (by decide) w143 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w156 : Array (Array ℕ) := #[#[220,0,0,0,0,0,1,6,12],
  #[109,0,1,0,1,5,6,5,8],
  #[96,0,1,2,8,0,5,5,8],
  #[94,0,0,2,9,0,5,5,8],
  #[90,0,1,1,10,0,5,5,8],
  #[88,0,0,1,11,0,5,5,8],
  #[84,0,1,0,12,0,5,5,8],
  #[82,0,0,0,13,0,5,5,8],
  #[76,1,0,1,13,0,5,5,8],
  #[73,1,1,0,14,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_156 : Valid 10 156 (by decide) w156 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w171 : Array (Array ℕ) := #[#[243,0,0,0,0,0,1,1,2],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1],
  #[162,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_171 : Valid 10 171 (by decide) w171 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w190 : Array (Array ℕ) := #[#[271,0,0,0,0,0,1,6,12],
  #[147,0,0,1,0,5,6,5,8],
  #[143,0,0,2,6,0,5,5,8],
  #[148,0,1,0,6,0,5,5,8],
  #[151,1,1,0,5,0,5,5,8],
  #[155,0,1,2,3,0,5,5,8],
  #[162,0,0,1,3,0,5,5,8],
  #[165,1,0,1,2,0,5,4,6],
  #[169,0,0,3,0,0,4,4,6],
  #[174,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_190 : Valid 10 190 (by decide) w190 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

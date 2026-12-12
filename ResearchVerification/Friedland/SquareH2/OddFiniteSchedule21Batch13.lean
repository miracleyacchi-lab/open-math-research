import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w413 : Array (Array ℕ) := #[#[605,0,0,0,0,0,1,6,12],
  #[309,0,0,0,1,15,6,5,8],
  #[342,1,0,1,11,0,5,5,8],
  #[197,1,0,0,41,0,5,5,8],
  #[256,0,1,0,29,0,5,5,8],
  #[313,0,1,2,16,0,5,5,8],
  #[372,1,0,1,5,0,5,5,8],
  #[227,1,0,0,35,0,5,5,8],
  #[286,0,1,0,23,0,5,5,8],
  #[343,0,1,2,10,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_413 : Valid 10 413 (by decide) w413 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w532 : Array (Array ℕ) := #[#[784,0,0,0,0,0,1,1,2],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1],
  #[522,0,0,0,0,0,1,5,8],
  #[343,1,1,0,35,0,5,5,8],
  #[432,1,0,1,17,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_532 : Valid 10 532 (by decide) w532 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w749 : Array (Array ℕ) := #[#[1109,0,0,0,0,0,1,6,12],
  #[610,0,0,1,0,21,6,5,8],
  #[720,0,0,1,3,0,5,5,8],
  #[488,0,1,1,49,0,5,5,8],
  #[629,1,1,0,21,0,5,5,8],
  #[399,1,0,1,67,0,5,5,8],
  #[542,0,0,2,38,0,5,5,8],
  #[683,1,0,1,10,0,5,5,8],
  #[455,0,0,0,57,0,5,5,8],
  #[594,0,1,2,27,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_749 : Valid 10 749 (by decide) w749 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w1254 : Array (Array ℕ) := #[#[1866,0,0,0,0,0,1,6,12],
  #[812,0,1,1,0,71,6,5,8],
  #[974,1,0,1,53,0,5,1,1],
  #[1244,0,0,0,0,0,1,5,8],
  #[886,0,0,1,71,0,5,5,8],
  #[1152,0,1,1,17,0,5,5,8],
  #[794,0,1,2,88,0,5,5,8],
  #[1062,0,0,3,34,0,5,5,8],
  #[705,1,1,0,107,0,5,5,8],
  #[974,1,0,1,53,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1254 : Valid 10 1254 (by decide) w1254 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

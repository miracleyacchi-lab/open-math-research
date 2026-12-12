import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w430 : Array (Array ℕ) := #[#[628,0,0,0,0,0,1,6,12],
  #[381,1,0,0,1,5,6,6,10],
  #[244,0,1,1,0,28,6,6,10],
  #[279,0,1,0,1,22,6,6,10],
  #[313,2,0,0,0,17,6,6,10],
  #[349,0,0,1,0,11,6,6,10],
  #[383,0,0,0,1,5,6,6,10],
  #[244,0,1,0,2,27,6,6,10],
  #[279,0,0,2,0,22,6,6,10],
  #[315,1,0,0,0,17,6,6,10],
  #[349,0,0,0,2,10,6,6,10],
  #[382,0,1,1,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_430 : Valid 12 430 (by decide) w430 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w499 : Array (Array ℕ) := #[#[731,0,0,0,0,0,1,6,12],
  #[359,0,1,0,0,21,6,6,10],
  #[407,0,1,0,0,13,6,6,10],
  #[454,0,1,0,0,5,6,6,10],
  #[304,0,0,1,0,30,6,6,10],
  #[352,0,0,1,0,22,6,6,10],
  #[400,0,0,1,0,14,6,6,10],
  #[447,0,0,1,0,6,6,6,10],
  #[295,0,1,1,0,31,6,6,10],
  #[343,0,1,1,0,23,6,6,10],
  #[391,0,1,1,0,15,6,6,10],
  #[439,0,1,1,0,7,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_499 : Valid 12 499 (by decide) w499 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w590 : Array (Array ℕ) := #[#[868,0,0,0,0,0,1,6,12],
  #[556,2,0,0,0,3,6,6,10],
  #[389,0,0,1,0,31,6,6,10],
  #[455,0,0,1,0,20,6,6,10],
  #[520,0,0,1,0,9,6,6,10],
  #[352,0,0,0,1,37,6,6,10],
  #[418,0,0,0,1,26,6,6,10],
  #[484,0,0,0,1,15,6,6,10],
  #[549,0,0,0,1,4,6,6,10],
  #[377,1,1,0,1,32,6,6,10],
  #[443,1,1,0,1,21,6,6,10],
  #[509,1,1,0,1,10,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_590 : Valid 12 590 (by decide) w590 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w725 : Array (Array ℕ) := #[#[1070,0,0,0,0,0,1,6,12],
  #[562,1,0,0,0,25,6,6,10],
  #[652,0,1,1,0,9,6,6,10],
  #[458,0,0,1,0,42,6,6,10],
  #[548,1,1,0,1,26,6,6,10],
  #[641,1,0,1,0,11,6,6,10],
  #[445,1,1,0,0,44,6,6,10],
  #[538,0,0,2,0,28,6,6,10],
  #[631,0,0,0,2,12,6,6,10],
  #[434,2,0,0,0,46,6,6,10],
  #[529,0,0,0,1,30,6,6,10],
  #[621,0,1,0,0,15,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_725 : Valid 12 725 (by decide) w725 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

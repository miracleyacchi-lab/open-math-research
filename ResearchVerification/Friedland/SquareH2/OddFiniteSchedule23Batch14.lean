import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w258 : Array (Array ℕ) := #[#[371,0,0,0,0,0,1,6,12],
  #[156,0,1,0,1,14,6,5,8],
  #[148,0,0,0,20,0,5,5,8],
  #[157,1,0,1,17,0,5,5,8],
  #[168,1,1,0,15,0,5,5,8],
  #[181,1,0,0,13,0,5,5,8],
  #[191,0,0,3,9,0,5,5,8],
  #[202,0,1,2,7,0,5,5,8],
  #[215,0,0,2,5,0,5,5,8],
  #[226,0,1,1,3,0,5,5,8],
  #[239,0,0,1,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_258 : Valid 11 258 (by decide) w258 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w289 : Array (Array ℕ) := #[#[418,0,0,0,0,0,1,6,12],
  #[241,0,0,2,0,5,6,5,8],
  #[252,0,1,1,4,0,5,5,8],
  #[271,1,0,0,1,0,5,5,8],
  #[147,1,0,0,26,0,5,5,8],
  #[166,0,1,0,22,0,5,5,8],
  #[183,0,1,2,17,0,5,5,8],
  #[203,1,0,1,14,0,5,5,8],
  #[222,0,1,1,10,0,5,5,8],
  #[242,1,0,0,7,0,5,5,8],
  #[261,0,1,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_289 : Valid 11 289 (by decide) w289 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w328 : Array (Array ℕ) := #[#[476,0,0,0,0,0,1,6,12],
  #[218,2,0,0,0,16,6,5,8],
  #[222,0,1,2,17,0,5,5,8],
  #[251,0,0,3,11,0,5,6,10],
  #[287,1,0,0,1,4,6,5,8],
  #[307,1,1,0,1,0,5,5,8],
  #[173,1,1,0,28,0,5,5,8],
  #[202,1,0,1,22,0,5,5,8],
  #[233,0,0,0,17,0,5,5,8],
  #[260,0,1,0,11,0,5,6,10],
  #[293,1,0,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_328 : Valid 11 328 (by decide) w328 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w381 : Array (Array ℕ) := #[#[556,0,0,0,0,0,1,6,12],
  #[342,0,0,1,0,4,6,5,8],
  #[188,0,1,0,36,0,5,5,8],
  #[231,0,0,0,28,0,5,5,8],
  #[270,1,0,1,19,0,5,6,10],
  #[322,0,1,1,0,7,6,6,10],
  #[356,1,0,0,0,2,6,5,8],
  #[204,0,0,3,31,0,5,5,8],
  #[245,0,1,2,23,0,5,5,8],
  #[288,0,0,2,15,0,5,6,10],
  #[336,1,1,0,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_381 : Valid 11 381 (by decide) w381 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

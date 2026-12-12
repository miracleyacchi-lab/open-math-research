import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w205 : Array (Array ℕ) := #[#[296,0,0,0,0,0,1,4,8],
  #[110,0,0,22,0,0,4,4,6],
  #[142,0,0,14,0,0,4,4,6],
  #[173,0,0,6,0,0,4,4,6],
  #[70,0,0,32,0,0,4,4,6],
  #[102,0,0,24,0,0,4,4,6],
  #[134,0,0,16,0,0,4,4,6],
  #[166,0,0,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_205 : Valid 8 205 (by decide) w205 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w266 : Array (Array ℕ) := #[#[388,0,0,0,0,0,1,5,10],
  #[249,0,0,1,1,0,5,4,6],
  #[120,2,1,33,0,0,4,4,6],
  #[172,2,1,20,0,0,4,4,6],
  #[223,2,1,7,0,0,4,4,6],
  #[103,0,0,39,0,0,4,4,6],
  #[155,0,0,26,0,0,4,4,6],
  #[207,0,0,13,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_266 : Valid 8 266 (by decide) w266 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w375 : Array (Array ℕ) := #[#[551,0,0,0,0,0,1,4,8],
  #[248,2,0,29,0,0,4,4,6],
  #[335,2,0,7,0,0,4,4,6],
  #[175,1,1,47,0,0,4,4,6],
  #[263,1,1,25,0,0,4,4,6],
  #[350,1,1,3,0,0,4,4,6],
  #[192,0,0,44,0,0,4,4,6],
  #[280,0,0,22,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_375 : Valid 8 375 (by decide) w375 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w630 : Array (Array ℕ) := #[#[933,0,0,0,0,0,1,4,8],
  #[252,0,1,92,0,0,4,4,6],
  #[423,2,0,49,0,0,4,4,6],
  #[596,1,0,6,0,0,4,4,6],
  #[348,2,1,67,0,0,4,4,6],
  #[521,1,1,24,0,0,4,4,6],
  #[275,2,0,86,0,0,4,4,6],
  #[449,1,0,43,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_630 : Valid 8 630 (by decide) w630 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

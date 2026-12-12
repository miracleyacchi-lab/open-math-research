import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w160 : Array (Array ℕ) := #[#[223,0,0,0,0,0,1,6,12],
  #[89,0,1,1,0,9,6,6,10],
  #[135,0,1,0,1,1,6,6,10],
  #[118,1,0,0,1,4,6,6,10],
  #[100,0,1,1,0,7,6,6,10],
  #[84,1,0,1,0,10,6,6,10],
  #[130,1,0,0,1,2,6,6,10],
  #[112,0,1,1,0,5,6,6,10],
  #[96,1,0,1,0,8,6,5,8],
  #[142,1,0,0,1,0,5,6,10],
  #[124,0,1,1,0,3,6,6,10],
  #[108,1,0,1,0,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_160 : Valid 12 160 (by decide) w160 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w169 : Array (Array ℕ) := #[#[237,0,0,0,0,0,1,6,12],
  #[130,1,1,0,1,3,6,6,10],
  #[115,0,1,0,2,5,6,6,10],
  #[101,2,0,0,0,9,6,4,6],
  #[150,2,0,1,0,0,4,6,10],
  #[136,2,0,0,0,3,6,6,10],
  #[121,1,0,0,1,5,6,6,10],
  #[106,0,0,0,2,7,6,6,10],
  #[89,1,1,0,1,10,6,6,10],
  #[142,0,0,0,2,1,6,6,10],
  #[124,1,1,0,1,4,6,6,10],
  #[110,0,1,0,2,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_169 : Valid 12 169 (by decide) w169 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w178 : Array (Array ℕ) := #[#[250,0,0,0,0,0,1,6,12],
  #[109,0,0,1,0,9,6,6,10],
  #[95,1,0,0,1,11,6,6,10],
  #[150,1,1,0,0,2,6,6,10],
  #[136,0,1,1,0,4,6,6,10],
  #[121,1,1,0,1,6,6,6,10],
  #[108,1,1,0,0,9,6,6,10],
  #[95,0,1,1,0,11,6,6,10],
  #[151,2,0,0,0,2,6,6,10],
  #[137,1,0,1,0,4,6,6,10],
  #[123,0,0,2,0,6,6,6,10],
  #[110,2,0,0,0,9,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_178 : Valid 12 178 (by decide) w178 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w189 : Array (Array ℕ) := #[#[267,0,0,0,0,0,1,6,12],
  #[160,0,0,0,0,3,6,6,10],
  #[148,0,0,0,0,5,6,6,10],
  #[136,0,0,0,0,7,6,6,10],
  #[124,0,0,0,0,9,6,6,10],
  #[113,0,0,0,0,11,6,4,6],
  #[172,1,0,1,0,0,4,6,10],
  #[160,1,0,1,0,2,6,6,10],
  #[148,1,0,1,0,4,6,6,10],
  #[136,1,0,1,0,6,6,6,10],
  #[124,1,0,1,0,8,6,6,10],
  #[113,1,0,1,0,10,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_189 : Valid 12 189 (by decide) w189 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

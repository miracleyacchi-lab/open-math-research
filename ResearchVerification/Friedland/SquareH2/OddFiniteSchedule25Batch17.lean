import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w276 : Array (Array ℕ) := #[#[397,0,0,0,0,0,1,6,12],
  #[215,1,0,0,0,8,6,6,10],
  #[219,0,0,0,2,6,6,6,10],
  #[222,0,1,1,0,6,6,6,10],
  #[227,0,1,0,1,5,6,6,10],
  #[231,2,0,0,0,5,6,6,10],
  #[237,0,0,1,0,4,6,6,10],
  #[242,0,0,0,1,3,6,6,10],
  #[243,1,1,0,1,2,6,6,10],
  #[250,0,1,0,0,2,6,6,10],
  #[253,1,0,1,0,1,6,5,8],
  #[258,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_276 : Valid 12 276 (by decide) w276 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w305 : Array (Array ℕ) := #[#[440,0,0,0,0,0,1,6,12],
  #[184,0,0,2,0,17,6,6,10],
  #[194,2,0,0,0,16,6,6,10],
  #[204,1,0,1,0,14,6,6,10],
  #[214,0,0,2,0,12,6,6,10],
  #[224,2,0,0,0,11,6,6,10],
  #[234,1,0,1,0,9,6,6,10],
  #[244,0,0,2,0,7,6,6,10],
  #[254,2,0,0,0,6,6,6,10],
  #[264,1,0,1,0,4,6,6,10],
  #[274,0,0,2,0,2,6,6,10],
  #[284,2,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_305 : Valid 12 305 (by decide) w305 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w338 : Array (Array ℕ) := #[#[490,0,0,0,0,0,1,6,12],
  #[281,2,0,0,0,7,6,6,10],
  #[299,0,0,1,0,4,6,6,10],
  #[315,0,0,0,1,1,6,6,10],
  #[197,0,0,1,0,21,6,6,10],
  #[214,0,0,0,1,18,6,6,10],
  #[227,1,1,0,1,15,6,6,10],
  #[246,0,1,0,0,13,6,6,10],
  #[261,1,0,1,0,10,6,6,10],
  #[278,1,0,0,1,7,6,6,10],
  #[297,0,0,0,0,5,6,6,10],
  #[310,1,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_338 : Valid 12 338 (by decide) w338 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w379 : Array (Array ℕ) := #[#[551,0,0,0,0,0,1,6,12],
  #[250,2,0,0,0,19,6,6,10],
  #[276,1,0,0,0,15,6,6,10],
  #[302,0,0,0,0,11,6,6,10],
  #[322,1,1,0,1,6,6,6,10],
  #[347,0,1,0,1,2,6,6,10],
  #[224,0,0,0,0,24,6,6,10],
  #[244,1,1,0,1,19,6,6,10],
  #[270,0,1,0,1,15,6,6,10],
  #[294,0,0,2,0,11,6,6,10],
  #[319,1,0,0,1,7,6,6,10],
  #[345,0,0,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_379 : Valid 12 379 (by decide) w379 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w176 : Array (Array ℕ) := #[#[251,0,0,0,0,0,1,5,10],
  #[92,1,0,1,14,0,5,4,6],
  #[80,2,0,21,0,0,4,4,6],
  #[94,1,0,18,0,0,4,4,6],
  #[108,0,0,15,0,0,4,4,6],
  #[117,2,1,11,0,0,4,4,6],
  #[131,1,1,8,0,0,4,4,6],
  #[145,0,1,5,0,0,4,4,6],
  #[156,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_176 : Valid 9 176 (by decide) w176 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w203 : Array (Array ℕ) := #[#[292,0,0,0,0,0,1,5,10],
  #[167,0,1,0,5,0,5,5,8],
  #[182,1,0,0,2,0,5,4,6],
  #[64,2,1,31,0,0,4,4,6],
  #[88,0,1,26,0,0,4,4,6],
  #[109,1,0,21,0,0,4,4,6],
  #[128,2,1,15,0,0,4,4,6],
  #[152,0,1,10,0,0,4,4,6],
  #[173,1,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_203 : Valid 9 203 (by decide) w203 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w242 : Array (Array ℕ) := #[#[350,0,0,0,0,0,1,5,10],
  #[148,0,1,2,15,0,5,4,6],
  #[158,0,0,19,0,0,4,5,8],
  #[201,0,1,0,6,0,5,4,6],
  #[225,0,0,2,0,0,4,4,6],
  #[97,1,1,33,0,0,4,4,6],
  #[132,1,0,25,0,0,4,4,6],
  #[165,1,1,16,0,0,4,5,8],
  #[207,0,1,1,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_242 : Valid 9 242 (by decide) w242 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w297 : Array (Array ℕ) := #[#[433,0,0,0,0,0,1,5,10],
  #[271,1,0,0,3,0,5,4,6],
  #[122,0,1,41,0,0,4,4,6],
  #[174,0,1,28,0,0,4,5,8],
  #[241,0,1,0,9,0,5,4,6],
  #[277,0,1,2,0,0,4,4,6],
  #[130,2,1,38,0,0,4,4,6],
  #[182,2,1,25,0,0,4,5,8],
  #[248,1,0,1,7,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_297 : Valid 9 297 (by decide) w297 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

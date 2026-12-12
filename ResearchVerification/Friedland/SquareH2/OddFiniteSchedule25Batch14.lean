import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w130 : Array (Array ℕ) := #[#[179,0,0,0,0,0,1,5,10],
  #[109,0,0,0,2,0,5,6,10],
  #[88,1,0,0,0,5,6,3,4],
  #[116,0,1,0,0,0,3,6,10],
  #[91,1,1,0,1,3,6,5,8],
  #[59,0,1,2,10,0,5,6,10],
  #[99,0,0,2,0,2,6,5,8],
  #[68,0,0,3,8,0,5,6,10],
  #[108,0,0,0,1,1,6,6,10],
  #[86,0,0,1,0,5,6,4,6],
  #[111,2,0,1,0,0,4,6,10],
  #[91,1,1,0,0,4,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_130 : Valid 12 130 (by decide) w130 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w137 : Array (Array ℕ) := #[#[189,0,0,0,0,0,1,6,12],
  #[92,0,0,0,2,4,6,5,8],
  #[59,0,1,0,13,0,5,6,10],
  #[104,0,0,0,2,2,6,6,10],
  #[83,0,1,0,1,6,6,5,8],
  #[116,0,0,0,2,0,5,6,10],
  #[94,0,1,0,1,4,6,5,8],
  #[63,0,0,1,12,0,5,6,10],
  #[106,0,1,0,1,2,6,6,10],
  #[87,0,0,1,0,6,6,5,8],
  #[118,0,1,0,1,0,5,6,10],
  #[99,0,0,1,0,4,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_137 : Valid 12 137 (by decide) w137 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w144 : Array (Array ℕ) := #[#[200,0,0,0,0,0,1,3,6],
  #[128,1,1,0,0,0,3,6,10],
  #[108,0,1,1,0,3,6,6,10],
  #[88,1,1,0,1,6,6,5,8],
  #[126,1,0,0,1,0,5,6,10],
  #[107,1,0,0,0,4,6,6,10],
  #[88,0,0,1,0,7,6,6,10],
  #[124,0,1,0,0,1,6,6,10],
  #[102,0,1,0,2,3,6,6,10],
  #[84,0,1,0,1,7,6,6,10],
  #[122,0,0,0,1,1,6,6,10],
  #[104,0,0,0,0,5,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_144 : Valid 12 144 (by decide) w144 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w151 : Array (Array ℕ) := #[#[210,0,0,0,0,0,1,6,12],
  #[109,1,0,0,1,4,6,6,10],
  #[91,0,1,0,1,7,6,6,10],
  #[134,0,0,0,0,1,6,6,10],
  #[112,2,0,0,0,4,6,6,10],
  #[94,1,1,0,0,7,6,4,6],
  #[136,0,0,1,0,0,4,6,10],
  #[115,0,1,0,2,2,6,6,10],
  #[99,0,0,0,1,6,6,6,10],
  #[79,0,0,2,0,9,6,6,10],
  #[118,1,1,0,1,2,6,6,10],
  #[103,1,0,0,0,6,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_151 : Valid 12 151 (by decide) w151 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

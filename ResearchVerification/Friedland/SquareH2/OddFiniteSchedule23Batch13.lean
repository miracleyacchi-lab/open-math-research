import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w178 : Array (Array ℕ) := #[#[252,0,0,0,0,0,1,5,10],
  #[155,0,1,0,2,0,5,5,8],
  #[146,0,0,3,2,0,5,5,8],
  #[140,0,1,0,5,0,5,5,8],
  #[131,0,0,3,5,0,5,5,8],
  #[125,0,1,0,8,0,5,5,8],
  #[116,0,0,3,8,0,5,5,8],
  #[110,0,1,0,11,0,5,5,8],
  #[101,0,0,3,11,0,5,5,8],
  #[95,0,1,0,14,0,5,5,8],
  #[87,0,0,3,14,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_178 : Valid 11 178 (by decide) w178 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w193 : Array (Array ℕ) := #[#[274,0,0,0,0,0,1,6,12],
  #[138,0,1,0,0,7,6,5,8],
  #[124,0,0,1,11,0,5,5,8],
  #[118,1,1,0,12,0,5,5,8],
  #[115,0,0,2,12,0,5,5,8],
  #[113,0,0,0,14,0,5,5,8],
  #[106,0,0,3,13,0,5,5,8],
  #[104,0,0,1,15,0,5,5,8],
  #[98,1,1,0,16,0,5,5,8],
  #[95,0,0,2,16,0,5,5,8],
  #[94,0,0,0,18,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_193 : Valid 11 193 (by decide) w193 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w210 : Array (Array ℕ) := #[#[300,0,0,0,0,0,1,1,2],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1],
  #[200,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_210 : Valid 11 210 (by decide) w210 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w231 : Array (Array ℕ) := #[#[331,0,0,0,0,0,1,6,12],
  #[180,0,0,0,1,6,6,5,8],
  #[176,0,0,0,9,0,5,5,8],
  #[181,0,0,0,8,0,5,5,8],
  #[186,0,0,0,7,0,5,5,8],
  #[191,0,0,0,6,0,5,5,8],
  #[196,0,0,0,5,0,5,5,8],
  #[201,0,0,0,4,0,5,5,8],
  #[206,0,0,0,3,0,5,5,8],
  #[211,0,0,0,2,0,5,5,8],
  #[216,0,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_231 : Valid 11 231 (by decide) w231 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

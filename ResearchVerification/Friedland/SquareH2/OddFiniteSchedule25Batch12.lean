import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w94 : Array (Array ℕ) := #[#[125,0,0,0,0,0,1,6,12],
  #[56,1,1,0,1,3,6,5,8],
  #[65,0,0,1,3,0,5,5,8],
  #[75,0,1,0,1,0,5,5,8],
  #[41,0,1,0,8,0,5,5,8],
  #[54,0,0,0,6,0,5,5,8],
  #[63,1,0,1,3,0,5,5,8],
  #[73,1,1,0,1,0,5,5,8],
  #[39,1,1,0,8,0,5,5,8],
  #[52,1,0,0,6,0,5,5,8],
  #[62,0,0,3,2,0,5,4,6],
  #[73,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 12 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w97 : Array (Array ℕ) := #[#[130,0,0,0,0,0,1,4,8],
  #[78,2,0,1,0,0,4,5,8],
  #[46,1,0,1,7,0,5,5,8],
  #[62,0,0,0,5,0,5,5,8],
  #[73,0,1,0,2,0,5,5,8],
  #[39,0,0,2,8,0,5,5,8],
  #[51,0,1,2,5,0,5,5,8],
  #[65,0,0,3,2,0,5,5,8],
  #[79,1,0,0,1,0,5,5,8],
  #[47,0,0,0,8,0,5,5,8],
  #[59,0,1,0,5,0,5,5,8],
  #[73,0,0,1,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_97 : Valid 12 97 (by decide) w97 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w102 : Array (Array ℕ) := #[#[137,0,0,0,0,0,1,6,12],
  #[70,0,0,0,2,2,6,6,10],
  #[83,1,0,0,0,1,6,5,8],
  #[49,0,1,0,8,0,5,5,8],
  #[65,0,1,1,4,0,5,6,10],
  #[85,0,0,0,0,1,6,5,8],
  #[49,0,0,2,7,0,5,5,8],
  #[65,0,0,3,3,0,5,5,8],
  #[81,1,1,0,1,0,5,5,8],
  #[50,1,0,0,8,0,5,5,8],
  #[66,1,0,1,4,0,5,5,8],
  #[84,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_102 : Valid 12 102 (by decide) w102 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w105 : Array (Array ℕ) := #[#[141,0,0,0,0,0,1,6,12],
  #[52,0,1,1,0,6,6,5,8],
  #[63,1,0,0,6,0,5,5,8],
  #[81,0,1,0,2,0,5,5,8],
  #[48,0,1,1,8,0,5,5,8],
  #[68,1,0,0,5,0,5,5,8],
  #[86,0,1,0,1,0,5,5,8],
  #[53,0,1,1,7,0,5,5,8],
  #[73,1,0,0,4,0,5,3,4],
  #[91,0,1,0,0,0,3,5,8],
  #[58,0,1,1,6,0,5,5,8],
  #[78,1,0,0,3,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_105 : Valid 12 105 (by decide) w105 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

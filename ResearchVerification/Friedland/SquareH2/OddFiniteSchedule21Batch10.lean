import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w107 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,6,12],
  #[76,1,1,0,1,2,6,5,8],
  #[60,0,1,0,7,0,5,5,8],
  #[46,0,0,2,9,0,5,5,8],
  #[82,0,1,2,1,0,5,5,8],
  #[68,1,1,0,5,0,5,5,8],
  #[56,0,1,0,8,0,5,4,6],
  #[94,0,0,1,0,0,4,5,8],
  #[77,0,1,2,2,0,5,5,8],
  #[64,1,1,0,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_107 : Valid 10 107 (by decide) w107 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w114 : Array (Array ℕ) := #[#[157,0,0,0,0,0,1,6,12],
  #[66,0,0,1,0,6,6,4,6],
  #[98,0,1,1,0,0,4,5,8],
  #[84,0,1,2,2,0,5,5,8],
  #[73,1,0,0,6,0,5,5,8],
  #[59,1,0,1,8,0,5,5,8],
  #[48,0,1,0,11,0,5,5,8],
  #[91,0,0,1,2,0,5,5,8],
  #[77,0,0,2,4,0,5,5,8],
  #[64,0,0,3,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_114 : Valid 10 114 (by decide) w114 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w123 : Array (Array ℕ) := #[#[171,0,0,0,0,0,1,6,12],
  #[99,0,1,0,0,2,6,5,8],
  #[83,0,1,2,4,0,5,5,8],
  #[73,1,0,1,7,0,5,5,8],
  #[62,0,1,1,9,0,5,5,8],
  #[53,1,0,0,12,0,5,5,8],
  #[102,1,0,0,2,0,5,5,8],
  #[91,0,1,0,4,0,5,5,8],
  #[78,0,1,2,5,0,5,5,8],
  #[69,1,0,1,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_123 : Valid 10 123 (by decide) w123 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w132 : Array (Array ℕ) := #[#[184,0,0,0,0,0,1,6,12],
  #[84,0,1,0,0,6,6,5,8],
  #[66,1,0,0,11,0,5,5,8],
  #[57,0,1,1,12,0,5,5,8],
  #[114,0,0,1,1,0,5,5,8],
  #[103,1,1,0,3,0,5,5,8],
  #[95,0,0,2,4,0,5,5,8],
  #[88,0,0,0,7,0,5,5,8],
  #[76,0,0,3,7,0,5,5,8],
  #[70,0,0,1,10,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_132 : Valid 10 132 (by decide) w132 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

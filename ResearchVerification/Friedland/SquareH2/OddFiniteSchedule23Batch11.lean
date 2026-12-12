import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w108 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,6,12],
  #[68,0,1,1,0,4,6,4,6],
  #[90,2,0,1,0,0,4,5,8],
  #[68,1,1,0,5,0,5,5,8],
  #[49,0,0,0,10,0,5,5,8],
  #[76,0,1,1,3,0,5,5,8],
  #[53,0,1,2,7,0,5,5,8],
  #[83,1,1,0,2,0,5,5,8],
  #[64,0,0,0,7,0,5,4,6],
  #[91,0,1,1,0,0,4,5,8],
  #[68,0,1,2,4,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_108 : Valid 11 108 (by decide) w108 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w115 : Array (Array ℕ) := #[#[158,0,0,0,0,0,1,4,8],
  #[97,2,0,1,0,0,4,5,8],
  #[78,1,0,0,5,0,5,5,8],
  #[56,1,1,0,9,0,5,5,8],
  #[92,0,1,0,2,0,5,5,8],
  #[71,0,0,1,6,0,5,5,8],
  #[49,0,1,1,10,0,5,5,8],
  #[83,0,0,3,2,0,5,5,8],
  #[64,1,0,0,8,0,5,5,8],
  #[100,0,0,0,1,0,5,5,8],
  #[78,0,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_115 : Valid 11 115 (by decide) w115 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w120 : Array (Array ℕ) := #[#[165,0,0,0,0,0,1,6,12],
  #[82,2,0,0,0,4,6,5,8],
  #[58,0,1,0,10,0,5,5,8],
  #[94,0,1,2,1,0,5,5,8],
  #[76,0,0,1,6,0,5,5,8],
  #[55,1,0,1,10,0,5,5,8],
  #[93,0,1,1,2,0,5,5,8],
  #[75,0,0,0,7,0,5,5,8],
  #[54,1,0,0,11,0,5,5,8],
  #[92,0,1,0,3,0,5,5,8],
  #[71,1,1,0,7,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 11 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w127 : Array (Array ℕ) := #[#[175,0,0,0,0,0,1,6,12],
  #[70,0,0,0,0,8,6,5,8],
  #[99,0,0,2,2,0,5,5,8],
  #[82,0,0,0,7,0,5,5,8],
  #[61,0,0,3,9,0,5,5,8],
  #[107,0,0,0,2,0,5,5,8],
  #[85,0,0,3,4,0,5,5,8],
  #[69,0,0,1,9,0,5,4,6],
  #[109,2,0,1,0,0,4,5,8],
  #[93,0,0,1,4,0,5,5,8],
  #[73,1,1,0,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_127 : Valid 11 127 (by decide) w127 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

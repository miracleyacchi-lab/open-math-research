import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w78 : Array (Array ℕ) := #[#[108,0,0,0,0,0,1,1,2],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1],
  #[72,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_78 : Valid 7 78 (by decide) w78 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w91 : Array (Array ℕ) := #[#[127,0,0,0,0,0,1,4,8],
  #[61,0,0,6,0,0,4,3,4],
  #[55,0,10,0,0,0,3,3,4],
  #[61,0,8,0,0,0,3,3,4],
  #[67,0,6,0,0,0,3,3,4],
  #[73,0,4,0,0,0,3,3,4],
  #[79,0,2,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_91 : Valid 7 91 (by decide) w91 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w110 : Array (Array ℕ) := #[#[155,0,0,0,0,0,1,3,6],
  #[17,0,29,0,0,0,3,3,4],
  #[32,0,24,0,0,0,3,3,4],
  #[47,0,19,0,0,0,3,3,4],
  #[62,0,14,0,0,0,3,3,4],
  #[77,0,9,0,0,0,3,3,4],
  #[92,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_110 : Valid 7 110 (by decide) w110 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w135 : Array (Array ℕ) := #[#[193,0,0,0,0,0,1,2,4],
  #[75,27,0,0,0,0,2,1,1],
  #[128,0,0,0,0,0,1,3,4],
  #[20,2,35,0,0,0,3,3,4],
  #[47,2,26,0,0,0,3,2,2],
  #[23,53,0,0,0,0,2,2,2],
  #[77,26,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_135 : Valid 7 135 (by decide) w135 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

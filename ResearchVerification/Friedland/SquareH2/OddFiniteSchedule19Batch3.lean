import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w32 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,4,8],
  #[5,1,1,4,0,0,4,2,2],
  #[15,5,0,0,0,0,2,2,2],
  #[0,13,0,0,0,0,2,1,1],
  #[25,0,0,0,0,0,1,2,2],
  #[9,8,0,0,0,0,2,3,4],
  #[8,1,5,0,0,0,3,3,4],
  #[2,0,8,0,0,0,3,2,2],
  #[24,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_32 : Valid 9 32 (by decide) w32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w33 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,2,4],
  #[4,11,0,0,0,0,2,3,4],
  #[8,0,6,0,0,0,3,3,4],
  #[1,1,8,0,0,0,3,1,1],
  #[26,0,0,0,0,0,1,2,2],
  #[12,7,0,0,0,0,2,3,4],
  #[10,2,4,0,0,0,3,3,4],
  #[6,0,7,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_33 : Valid 9 33 (by decide) w33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w34 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,3,6],
  #[0,2,8,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[15,6,0,0,0,0,2,2,2],
  #[3,12,0,0,0,0,2,3,4],
  #[9,0,6,0,0,0,3,3,4],
  #[4,0,8,0,0,0,3,1,1],
  #[27,0,0,0,0,0,1,2,2],
  #[16,6,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_34 : Valid 9 34 (by decide) w34 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w35 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,2,4],
  #[12,8,0,0,0,0,2,2,2],
  #[2,13,0,0,0,0,2,3,4],
  #[10,0,6,0,0,0,3,3,4],
  #[3,2,7,0,0,0,3,3,4],
  #[0,1,9,0,0,0,3,1,1],
  #[28,0,0,0,0,0,1,2,2],
  #[18,5,0,0,0,0,2,2,2],
  #[9,10,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 9 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

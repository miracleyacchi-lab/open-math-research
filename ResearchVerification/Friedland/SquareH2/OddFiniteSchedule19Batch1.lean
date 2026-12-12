import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w24 : Array (Array ℕ) := #[#[26,0,0,0,0,0,1,3,6],
  #[4,1,4,0,0,0,3,2,2],
  #[6,6,0,0,0,0,2,1,1],
  #[17,0,0,0,0,0,1,3,4],
  #[1,1,5,0,0,0,3,2,2],
  #[0,9,0,0,0,0,2,2,2],
  #[13,2,0,0,0,0,2,3,4],
  #[0,0,6,0,0,0,3,3,4],
  #[6,2,3,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 9 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w25 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,4,8],
  #[0,2,1,3,0,0,4,3,4],
  #[3,2,4,0,0,0,3,2,2],
  #[9,5,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[4,0,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,1,1],
  #[18,0,0,0,0,0,1,3,4],
  #[5,0,5,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 9 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w26 : Array (Array ℕ) := #[#[29,0,0,0,0,0,1,2,4],
  #[2,9,0,0,0,0,2,1,1],
  #[19,0,0,0,0,0,1,3,4],
  #[4,2,4,0,0,0,3,2,2],
  #[13,3,0,0,0,0,2,3,4],
  #[1,2,5,0,0,0,3,2,2],
  #[7,6,0,0,0,0,2,3,4],
  #[0,0,7,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_26 : Valid 9 26 (by decide) w26 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w27 : Array (Array ℕ) := #[#[30,0,0,0,0,0,1,3,6],
  #[0,2,6,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[20,0,0,0,0,0,1,3,4],
  #[7,1,4,0,0,0,3,1,1],
  #[21,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_27 : Valid 9 27 (by decide) w27 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

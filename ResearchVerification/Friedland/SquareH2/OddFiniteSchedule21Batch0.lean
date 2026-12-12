import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w21 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,4,8],
  #[3,2,0,2,0,0,4,2,2],
  #[8,3,0,0,0,0,2,3,4],
  #[3,0,4,0,0,0,3,2,2],
  #[12,1,0,0,0,0,2,3,4],
  #[4,1,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[6,0,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[6,0,3,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 10 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w22 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,1,2],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[0,2,4,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[0,2,4,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,1,2,0,0,0,3,3,4],
  #[1,2,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 10 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w24 : Array (Array ℕ) := #[#[25,0,0,0,0,0,1,3,6],
  #[0,0,6,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[1,8,0,0,0,0,2,3,4],
  #[5,0,4,0,0,0,3,3,4],
  #[1,1,5,0,0,0,3,1,1],
  #[17,0,0,0,0,0,1,2,2],
  #[9,4,0,0,0,0,2,2,2],
  #[2,8,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_24 : Valid 10 24 (by decide) w24 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w25 : Array (Array ℕ) := #[#[27,0,0,0,0,0,1,2,4],
  #[12,3,0,0,0,0,2,2,2],
  #[8,5,0,0,0,0,2,2,2],
  #[4,7,0,0,0,0,2,2,2],
  #[0,9,0,0,0,0,2,3,4],
  #[5,2,3,0,0,0,3,3,4],
  #[4,1,4,0,0,0,3,3,4],
  #[3,0,5,0,0,0,3,3,4],
  #[0,2,5,0,0,0,3,1,1],
  #[19,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_25 : Valid 10 25 (by decide) w25 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w16 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,1,2],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1],
  #[11,0,0,0,0,0,1,2,2],
  #[2,5,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_16 : Valid 7 16 (by decide) w16 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w18 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,6],
  #[0,1,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[7,3,0,0,0,0,2,2,2],
  #[2,6,0,0,0,0,2,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[8,3,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_18 : Valid 7 18 (by decide) w18 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w19 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,2,4],
  #[8,3,0,0,0,0,2,2,2],
  #[4,5,0,0,0,0,2,2,2],
  #[0,7,0,0,0,0,2,3,4],
  #[6,0,3,0,0,0,3,1,1],
  #[14,0,0,0,0,0,1,2,2],
  #[11,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 7 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w20 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,3,6],
  #[3,2,3,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,2,2],
  #[13,1,0,0,0,0,2,2,2],
  #[11,2,0,0,0,0,2,2,2],
  #[9,3,0,0,0,0,2,2,2],
  #[8,4,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 7 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

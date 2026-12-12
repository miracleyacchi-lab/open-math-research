import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w17 : Array (Array ℕ) := #[#[17,0,0,0,0,0,1,3,6],
  #[1,1,3,0,0,0,3,2,2],
  #[0,6,0,0,0,0,2,2,2],
  #[8,2,0,0,0,0,2,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1],
  #[12,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_17 : Valid 8 17 (by decide) w17 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w19 : Array (Array ℕ) := #[#[20,0,0,0,0,0,1,3,6],
  #[4,2,2,0,0,0,3,2,2],
  #[11,1,0,0,0,0,2,3,4],
  #[2,0,4,0,0,0,3,2,2],
  #[4,5,0,0,0,0,2,1,1],
  #[13,0,0,0,0,0,1,3,4],
  #[1,2,3,0,0,0,3,2,2],
  #[6,4,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 8 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w20 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,3,6],
  #[0,0,5,0,0,0,3,2,2],
  #[3,6,0,0,0,0,2,1,1],
  #[14,0,0,0,0,0,1,3,4],
  #[4,1,3,0,0,0,3,2,2],
  #[12,1,0,0,0,0,2,3,4],
  #[2,2,3,0,0,0,3,2,2],
  #[11,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 8 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w21 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,2,4],
  #[7,4,0,0,0,0,2,3,4],
  #[2,1,4,0,0,0,3,2,2],
  #[11,2,0,0,0,0,2,3,4],
  #[3,2,3,0,0,0,3,1,1],
  #[15,0,0,0,0,0,1,3,4],
  #[7,0,3,0,0,0,3,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 8 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

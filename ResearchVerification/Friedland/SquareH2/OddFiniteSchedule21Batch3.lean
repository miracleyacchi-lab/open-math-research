import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w35 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,4,8],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[20,0,1,1,0,0,4,4,6],
  #[8,2,0,4,0,0,4,4,6],
  #[22,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 10 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[42,0,0,0,0,0,1,5,10],
  #[14,1,1,0,2,0,5,3,4],
  #[21,2,1,0,0,0,3,4,6],
  #[14,0,1,3,0,0,4,2,2],
  #[24,2,0,0,0,0,2,4,6],
  #[16,0,0,3,0,0,4,4,6],
  #[4,1,1,5,0,0,4,4,6],
  #[17,0,1,2,0,0,4,4,6],
  #[7,1,0,5,0,0,4,4,6],
  #[22,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 10 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w37 : Array (Array ℕ) := #[#[44,0,0,0,0,0,1,3,6],
  #[22,2,1,0,0,0,3,4,6],
  #[13,2,0,3,0,0,4,4,6],
  #[3,2,1,5,0,0,4,4,6],
  #[17,2,0,2,0,0,4,4,6],
  #[7,2,1,4,0,0,4,4,6],
  #[21,2,0,1,0,0,4,4,6],
  #[11,2,1,3,0,0,4,2,2],
  #[25,2,0,0,0,0,2,4,6],
  #[16,2,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 10 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,5,10],
  #[18,1,0,0,2,0,5,4,6],
  #[4,2,1,5,0,0,4,4,6],
  #[22,0,0,2,0,0,4,4,6],
  #[11,2,0,4,0,0,4,3,4],
  #[27,0,1,0,0,0,3,4,6],
  #[15,2,1,2,0,0,4,4,6],
  #[9,1,0,5,0,0,4,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[15,1,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 10 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

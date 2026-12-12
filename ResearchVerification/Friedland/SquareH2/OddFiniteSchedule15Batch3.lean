import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,3,6],
  #[3,2,8,0,0,0,3,3,4],
  #[20,2,2,0,0,0,3,3,4],
  #[5,1,8,0,0,0,3,3,4],
  #[22,1,2,0,0,0,3,3,4],
  #[7,0,8,0,0,0,3,3,4],
  #[25,0,2,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 7 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w39 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,2,4],
  #[23,5,0,0,0,0,2,3,4],
  #[13,0,7,0,0,0,3,1,1],
  #[33,0,0,0,0,0,1,2,2],
  #[1,16,0,0,0,0,2,3,4],
  #[0,2,10,0,0,0,3,2,2],
  #[14,10,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 7 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[54,0,0,0,0,0,1,3,6],
  #[12,2,7,0,0,0,3,1,1],
  #[36,0,0,0,0,0,1,2,2],
  #[6,15,0,0,0,0,2,3,4],
  #[7,0,10,0,0,0,3,2,2],
  #[28,4,0,0,0,0,2,3,4],
  #[17,1,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 7 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[59,0,0,0,0,0,1,1,2],
  #[39,0,0,0,0,0,1,2,2],
  #[11,14,0,0,0,0,2,3,4],
  #[11,1,9,0,0,0,3,1,1],
  #[39,0,0,0,0,0,1,2,2],
  #[11,14,0,0,0,0,2,3,4],
  #[11,1,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 7 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

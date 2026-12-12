import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w36 : Array (Array ℕ) := #[#[43,0,0,0,0,0,1,3,6],
  #[5,0,8,0,0,0,3,3,4],
  #[1,1,9,0,0,0,3,1,1],
  #[29,0,0,0,0,0,1,2,2],
  #[21,4,0,0,0,0,2,2,2],
  #[13,8,0,0,0,0,2,2,2],
  #[5,12,0,0,0,0,2,3,4],
  #[12,1,5,0,0,0,3,3,4],
  #[8,2,6,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 9 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w37 : Array (Array ℕ) := #[#[45,0,0,0,0,0,1,3,6],
  #[23,2,1,0,0,0,3,4,6],
  #[22,2,0,1,0,0,4,4,6],
  #[19,2,1,1,0,0,4,4,6],
  #[18,2,0,2,0,0,4,4,6],
  #[15,2,1,2,0,0,4,4,6],
  #[14,2,0,3,0,0,4,4,6],
  #[11,2,1,3,0,0,4,3,4],
  #[3,2,8,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 9 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[49,0,0,0,0,0,1,4,8],
  #[21,0,0,3,0,0,4,4,6],
  #[18,2,1,2,0,0,4,4,6],
  #[20,1,1,2,0,0,4,4,6],
  #[22,0,1,2,0,0,4,4,6],
  #[21,2,0,2,0,0,4,4,6],
  #[23,1,0,2,0,0,4,4,6],
  #[25,0,0,2,0,0,4,4,6],
  #[23,2,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 9 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w41 : Array (Array ℕ) := #[#[50,0,0,0,0,0,1,5,10],
  #[13,1,0,1,3,0,5,4,6],
  #[7,2,1,5,0,0,4,4,6],
  #[11,0,1,5,0,0,4,4,6],
  #[12,1,0,5,0,0,4,4,6],
  #[11,2,1,4,0,0,4,4,6],
  #[15,0,1,4,0,0,4,4,6],
  #[16,1,0,4,0,0,4,4,6],
  #[16,2,1,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 9 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

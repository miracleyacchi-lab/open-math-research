import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,6],
  #[26,0,6,0,0,0,3,3,4],
  #[14,0,10,0,0,0,3,3,4],
  #[3,0,14,0,0,0,3,3,4],
  #[37,2,1,0,0,0,3,3,4],
  #[25,2,5,0,0,0,3,3,4],
  #[14,2,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 7 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w55 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,3,6],
  #[8,0,14,0,0,0,3,1,1],
  #[49,0,0,0,0,0,1,2,2],
  #[29,10,0,0,0,0,2,2,2],
  #[9,20,0,0,0,0,2,3,4],
  #[19,0,10,0,0,0,3,3,4],
  #[9,1,13,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_55 : Valid 7 55 (by decide) w55 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w62 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,4,8],
  #[45,2,1,1,0,0,4,3,4],
  #[38,0,6,0,0,0,3,3,4],
  #[30,1,8,0,0,0,3,3,4],
  #[22,2,10,0,0,0,3,3,4],
  #[17,0,13,0,0,0,3,3,4],
  #[10,1,15,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 7 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w69 : Array (Array ℕ) := #[#[94,0,0,0,0,0,1,3,6],
  #[22,1,13,0,0,0,3,3,4],
  #[17,2,14,0,0,0,3,3,4],
  #[15,0,16,0,0,0,3,3,4],
  #[10,1,17,0,0,0,3,3,4],
  #[5,2,18,0,0,0,3,3,4],
  #[4,0,20,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 7 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

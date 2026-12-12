import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w51 : Array (Array ℕ) := #[#[66,0,0,0,0,0,1,3,6],
  #[8,2,11,0,0,0,3,2,2],
  #[28,8,0,0,0,0,2,3,4],
  #[13,1,10,0,0,0,3,2,2],
  #[36,4,0,0,0,0,2,3,4],
  #[18,0,9,0,0,0,3,1,1],
  #[44,0,0,0,0,0,1,3,4],
  #[20,2,7,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_51 : Valid 8 51 (by decide) w51 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[74,0,0,0,0,0,1,2,4],
  #[41,4,0,0,0,0,2,2,2],
  #[0,25,0,0,0,0,2,1,1],
  #[49,0,0,0,0,0,1,2,2],
  #[7,21,0,0,0,0,2,3,4],
  #[8,0,14,0,0,0,3,2,2],
  #[33,8,0,0,0,0,2,3,4],
  #[19,2,9,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 8 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w59 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,4,8],
  #[32,0,0,5,0,0,4,3,4],
  #[1,2,16,0,0,0,3,4,6],
  #[44,0,0,2,0,0,4,4,6],
  #[28,2,0,5,0,0,4,3,4],
  #[0,1,17,0,0,0,3,4,6],
  #[40,2,0,2,0,0,4,3,4],
  #[18,1,11,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 8 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w64 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,4,8],
  #[15,2,1,9,0,0,4,4,6],
  #[45,2,0,2,0,0,4,4,6],
  #[33,2,0,5,0,0,4,3,4],
  #[6,2,16,0,0,0,3,3,4],
  #[50,2,1,0,0,0,3,4,6],
  #[38,2,1,3,0,0,4,4,6],
  #[27,2,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_64 : Valid 8 64 (by decide) w64 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

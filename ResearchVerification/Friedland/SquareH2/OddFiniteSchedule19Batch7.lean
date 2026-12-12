import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w62 : Array (Array ℕ) := #[#[81,0,0,0,0,0,1,5,10],
  #[28,0,0,3,3,0,5,4,6],
  #[40,1,0,3,0,0,4,4,6],
  #[20,0,1,8,0,0,4,4,6],
  #[37,1,1,3,0,0,4,4,6],
  #[19,0,0,9,0,0,4,4,6],
  #[36,1,0,4,0,0,4,4,6],
  #[16,0,1,9,0,0,4,4,6],
  #[34,1,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_62 : Valid 9 62 (by decide) w62 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w67 : Array (Array ℕ) := #[#[89,0,0,0,0,0,1,4,8],
  #[51,0,0,2,0,0,4,4,6],
  #[32,0,0,7,0,0,4,4,6],
  #[55,0,0,1,0,0,4,4,6],
  #[36,0,0,6,0,0,4,1,1],
  #[59,0,0,0,0,0,1,4,6],
  #[39,0,0,5,0,0,4,4,6],
  #[20,0,0,10,0,0,4,4,6],
  #[44,0,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 9 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w70 : Array (Array ℕ) := #[#[93,0,0,0,0,0,1,5,10],
  #[38,1,1,0,4,0,5,3,4],
  #[57,1,1,0,0,0,3,4,6],
  #[39,0,1,5,0,0,4,4,6],
  #[19,2,0,10,0,0,4,4,6],
  #[45,1,1,3,0,0,4,4,6],
  #[28,0,1,8,0,0,4,4,6],
  #[51,2,1,1,0,0,4,4,6],
  #[34,1,1,6,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 9 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w75 : Array (Array ℕ) := #[#[101,0,0,0,0,0,1,3,6],
  #[62,1,1,0,0,0,3,4,6],
  #[45,1,0,5,0,0,4,4,6],
  #[27,1,1,9,0,0,4,4,6],
  #[56,2,1,1,0,0,4,4,6],
  #[39,2,0,6,0,0,4,4,6],
  #[21,2,1,10,0,0,4,4,6],
  #[55,0,0,3,0,0,4,4,6],
  #[37,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_75 : Valid 9 75 (by decide) w75 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

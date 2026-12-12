import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w42 : Array (Array ℕ) := #[#[52,0,0,0,0,0,1,2,4],
  #[3,16,0,0,0,0,2,2,2],
  #[9,13,0,0,0,0,2,2,2],
  #[15,10,0,0,0,0,2,2,2],
  #[21,7,0,0,0,0,2,2,2],
  #[27,4,0,0,0,0,2,2,2],
  #[33,1,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,1,1],
  #[35,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 9 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[56,0,0,0,0,0,1,5,10],
  #[18,1,1,0,3,0,5,4,6],
  #[19,0,1,4,0,0,4,4,6],
  #[22,2,0,3,0,0,4,4,6],
  #[28,1,0,2,0,0,4,4,6],
  #[33,0,0,1,0,0,4,4,6],
  #[8,1,0,7,0,0,4,4,6],
  #[14,0,0,6,0,0,4,4,6],
  #[16,2,1,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 9 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w46 : Array (Array ℕ) := #[#[58,0,0,0,0,0,1,5,10],
  #[32,1,0,0,1,0,5,3,4],
  #[35,0,1,0,0,0,3,4,6],
  #[10,1,1,6,0,0,4,4,6],
  #[15,2,0,5,0,0,4,4,6],
  #[23,0,0,4,0,0,4,4,6],
  #[26,1,1,2,0,0,4,4,6],
  #[30,2,0,1,0,0,4,4,6],
  #[9,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_46 : Valid 9 46 (by decide) w46 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w49 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,5,10],
  #[27,0,0,0,3,0,5,4,6],
  #[30,0,0,3,0,0,4,4,6],
  #[37,0,0,1,0,0,4,4,6],
  #[14,0,0,7,0,0,4,4,6],
  #[22,0,0,5,0,0,4,4,6],
  #[30,0,0,3,0,0,4,4,6],
  #[37,0,0,1,0,0,4,4,6],
  #[15,0,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 9 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

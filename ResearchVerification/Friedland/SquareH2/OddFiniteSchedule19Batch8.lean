import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w82 : Array (Array ℕ) := #[#[111,0,0,0,0,0,1,5,10],
  #[55,0,0,1,3,0,5,4,6],
  #[35,0,0,10,0,0,4,3,4],
  #[71,0,1,0,0,0,3,4,6],
  #[55,0,1,4,0,0,4,4,6],
  #[39,0,1,8,0,0,4,4,6],
  #[24,0,1,12,0,0,4,4,6],
  #[62,0,0,3,0,0,4,4,6],
  #[47,0,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 9 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w87 : Array (Array ℕ) := #[#[118,0,0,0,0,0,1,5,10],
  #[41,0,0,1,7,0,5,4,6],
  #[71,0,0,2,0,0,4,4,6],
  #[54,1,1,5,0,0,4,4,6],
  #[39,2,0,9,0,0,4,4,6],
  #[28,0,0,13,0,0,4,4,6],
  #[67,2,0,2,0,0,4,4,6],
  #[55,0,0,6,0,0,4,4,6],
  #[39,1,1,9,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_87 : Valid 9 87 (by decide) w87 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w94 : Array (Array ℕ) := #[#[129,0,0,0,0,0,1,5,10],
  #[69,0,1,1,2,0,5,4,6],
  #[54,0,0,8,0,0,4,4,6],
  #[40,1,0,11,0,0,4,4,6],
  #[27,2,0,14,0,0,4,4,6],
  #[78,0,0,2,0,0,4,4,6],
  #[64,1,0,5,0,0,4,4,6],
  #[50,2,0,8,0,0,4,4,6],
  #[40,0,1,11,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 9 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w103 : Array (Array ℕ) := #[#[142,0,0,0,0,0,1,5,10],
  #[55,1,1,0,7,0,5,4,6],
  #[33,2,1,14,0,0,4,2,2],
  #[91,2,0,0,0,0,2,4,6],
  #[80,2,1,2,0,0,4,4,6],
  #[71,2,0,5,0,0,4,4,6],
  #[60,2,1,7,0,0,4,4,6],
  #[51,2,0,10,0,0,4,4,6],
  #[41,2,1,12,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_103 : Valid 9 103 (by decide) w103 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

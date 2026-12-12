import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w49 : Array (Array ℕ) := #[#[61,0,0,0,0,0,1,6,12],
  #[27,0,0,2,0,1,6,4,6],
  #[18,2,1,4,0,0,4,4,6],
  #[19,1,0,5,0,0,4,4,6],
  #[18,0,1,5,0,0,4,4,6],
  #[14,2,1,5,0,0,4,4,6],
  #[15,1,0,6,0,0,4,4,6],
  #[14,0,1,6,0,0,4,4,6],
  #[10,2,1,6,0,0,4,4,6],
  #[12,1,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_49 : Valid 10 49 (by decide) w49 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w52 : Array (Array ℕ) := #[#[65,0,0,0,0,0,1,5,10],
  #[17,0,0,3,3,0,5,4,6],
  #[11,1,1,7,0,0,4,4,6],
  #[12,2,0,7,0,0,4,4,6],
  #[16,0,0,7,0,0,4,4,6],
  #[15,1,1,6,0,0,4,4,6],
  #[16,2,0,6,0,0,4,4,6],
  #[20,0,0,6,0,0,4,4,6],
  #[19,1,1,5,0,0,4,4,6],
  #[21,2,0,5,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_52 : Valid 10 52 (by decide) w52 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[67,0,0,0,0,0,1,6,12],
  #[33,1,0,1,0,1,6,4,6],
  #[31,1,0,3,0,0,4,4,6],
  #[32,1,1,2,0,0,4,4,6],
  #[35,1,0,2,0,0,4,4,6],
  #[36,1,1,1,0,0,4,4,6],
  #[39,1,0,1,0,0,4,3,4],
  #[40,1,1,0,0,0,3,2,2],
  #[42,1,0,0,0,0,2,4,6],
  #[10,2,0,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 10 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,6,12],
  #[30,0,0,0,0,3,6,4,6],
  #[20,2,0,6,0,0,4,4,6],
  #[26,1,0,5,0,0,4,4,6],
  #[32,0,0,4,0,0,4,4,6],
  #[33,2,1,2,0,0,4,4,6],
  #[39,1,1,1,0,0,4,3,4],
  #[44,0,1,0,0,0,3,4,6],
  #[13,0,1,8,0,0,4,4,6],
  #[17,2,0,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 10 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

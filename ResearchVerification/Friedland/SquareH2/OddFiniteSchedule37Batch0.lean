import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w37 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,6,12],
  #[12,0,1,1,0,1,6,6,10],
  #[11,0,1,0,1,1,6,6,10],
  #[10,2,0,0,0,2,6,1,1],
  #[25,0,0,0,0,0,1,3,4],
  #[20,1,1,0,0,0,3,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[17,1,0,0,0,1,6,5,8],
  #[15,0,0,0,2,0,5,6,10],
  #[12,0,1,1,0,1,6,6,10],
  #[11,0,1,0,1,1,6,6,10],
  #[10,2,0,0,0,2,6,1,1],
  #[25,0,0,0,0,0,1,3,4],
  #[20,1,1,0,0,0,3,4,6],
  #[17,2,0,1,0,0,4,4,6],
  #[17,0,0,2,0,0,4,6,10],
  #[18,1,0,0,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 18 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,1,2],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[26,0,0,0,0,0,1,1,1],
  #[27,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 18 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w39 : Array (Array ℕ) := #[#[40,0,0,0,0,0,1,5,10],
  #[19,0,1,0,1,0,5,4,6],
  #[20,0,1,1,0,0,4,3,4],
  #[20,2,1,0,0,0,3,2,2],
  #[24,1,0,0,0,0,2,6,10],
  #[11,0,0,0,2,1,6,6,10],
  #[13,1,0,0,0,2,6,6,10],
  #[13,0,0,2,0,1,6,5,8],
  #[14,0,1,0,2,0,5,6,10],
  #[16,1,1,0,0,1,6,6,10],
  #[21,0,0,0,0,1,6,5,8],
  #[20,1,0,0,1,0,5,4,6],
  #[21,1,0,1,0,0,4,3,4],
  #[23,0,1,0,0,0,3,6,10],
  #[9,1,0,1,0,2,6,6,10],
  #[12,0,1,0,0,2,6,6,10],
  #[11,1,1,0,1,1,6,6,10],
  #[18,0,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_39 : Valid 18 39 (by decide) w39 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w40 : Array (Array ℕ) := #[#[41,0,0,0,0,0,1,6,12],
  #[12,1,1,0,1,1,6,6,10],
  #[16,1,0,1,0,1,6,6,10],
  #[22,0,0,0,0,1,6,4,6],
  #[20,2,0,1,0,0,4,2,2],
  #[25,1,0,0,0,0,2,6,10],
  #[13,0,1,0,0,2,6,6,10],
  #[15,1,0,0,1,1,6,6,10],
  #[17,1,1,0,0,1,6,4,6],
  #[20,0,0,2,0,0,4,3,4],
  #[20,2,1,0,0,0,3,6,10],
  #[10,1,0,1,0,2,6,6,10],
  #[16,0,0,0,0,2,6,5,8],
  #[15,0,1,0,2,0,5,6,10],
  #[20,1,0,0,0,1,6,4,6],
  #[21,0,1,1,0,0,4,2,2],
  #[23,2,0,0,0,0,2,6,10],
  #[12,1,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_40 : Valid 18 40 (by decide) w40 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

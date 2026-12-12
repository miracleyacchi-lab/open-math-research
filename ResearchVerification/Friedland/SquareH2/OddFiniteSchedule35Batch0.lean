import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w35 : Array (Array ℕ) := #[#[35,0,0,0,0,0,1,6,12],
  #[12,1,0,1,0,1,6,5,8],
  #[14,1,1,0,1,0,5,4,6],
  #[19,0,0,1,0,0,4,5,8],
  #[6,0,0,2,2,0,5,5,8],
  #[9,1,1,0,2,0,5,6,10],
  #[16,1,0,0,0,1,6,4,6],
  #[16,2,0,1,0,0,4,1,1],
  #[23,0,0,0,0,0,1,5,8],
  #[10,0,0,1,2,0,5,4,6],
  #[12,0,0,3,0,0,4,5,8],
  #[19,0,0,0,1,0,5,2,2],
  #[19,2,0,0,0,0,2,5,8],
  #[7,0,0,3,1,0,5,5,8],
  #[14,0,0,0,2,0,5,4,6],
  #[16,0,0,2,0,0,4,3,4],
  #[20,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_35 : Valid 17 35 (by decide) w35 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w36 : Array (Array ℕ) := #[#[37,0,0,0,0,0,1,2,4],
  #[22,1,0,0,0,0,2,5,8],
  #[9,0,1,2,1,0,5,5,8],
  #[15,1,1,0,1,0,5,3,4],
  #[21,0,1,0,0,0,3,5,8],
  #[9,1,0,1,2,0,5,6,10],
  #[17,1,0,0,0,1,6,3,4],
  #[17,2,1,0,0,0,3,5,8],
  #[8,0,1,1,2,0,5,6,10],
  #[16,0,1,0,0,1,6,4,6],
  #[18,1,0,1,0,0,4,5,8],
  #[8,1,0,0,3,0,5,5,8],
  #[15,0,0,0,2,0,5,4,6],
  #[17,0,1,1,0,0,4,5,8],
  #[7,0,1,0,3,0,5,6,10],
  #[13,1,0,1,0,1,6,5,8],
  #[18,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_36 : Valid 17 36 (by decide) w36 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w37 : Array (Array ℕ) := #[#[38,0,0,0,0,0,1,5,10],
  #[15,1,1,0,1,0,5,5,8],
  #[5,0,1,2,2,0,5,5,8],
  #[16,0,0,0,2,0,5,3,4],
  #[18,2,1,0,0,0,3,5,8],
  #[12,0,0,1,2,0,5,5,8],
  #[18,1,0,0,1,0,5,5,8],
  #[8,0,0,2,2,0,5,6,10],
  #[16,2,0,0,0,1,6,2,2],
  #[21,2,0,0,0,0,2,5,8],
  #[13,0,1,0,2,0,5,4,6],
  #[17,2,0,1,0,0,4,5,8],
  #[9,0,1,1,2,0,5,5,8],
  #[15,1,1,0,1,0,5,5,8],
  #[5,0,1,2,2,0,5,5,8],
  #[16,0,0,0,2,0,5,3,4],
  #[19,2,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_37 : Valid 17 37 (by decide) w37 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w38 : Array (Array ℕ) := #[#[39,0,0,0,0,0,1,6,12],
  #[13,0,0,2,0,1,6,4,6],
  #[18,2,0,1,0,0,4,6,10],
  #[14,1,0,0,1,1,6,4,6],
  #[20,1,0,1,0,0,4,6,10],
  #[16,0,0,0,1,1,6,4,6],
  #[22,0,0,1,0,0,4,6,10],
  #[14,0,1,1,0,1,6,3,4],
  #[19,2,1,0,0,0,3,5,8],
  #[14,0,1,0,2,0,5,3,4],
  #[21,1,1,0,0,0,3,6,10],
  #[15,1,0,1,0,1,6,3,4],
  #[23,0,1,0,0,0,3,6,10],
  #[17,0,0,1,0,1,6,2,2],
  #[22,2,0,0,0,0,2,5,8],
  #[17,0,0,0,2,0,5,2,2],
  #[25,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_38 : Valid 17 38 (by decide) w38 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

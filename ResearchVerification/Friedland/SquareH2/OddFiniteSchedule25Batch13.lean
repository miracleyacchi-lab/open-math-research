import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w110 : Array (Array ℕ) := #[#[149,0,0,0,0,0,1,6,12],
  #[79,0,0,2,0,2,6,5,8],
  #[46,0,0,1,10,0,5,5,8],
  #[68,1,0,0,6,0,5,6,10],
  #[91,1,0,0,0,1,6,5,8],
  #[60,0,0,0,8,0,5,6,10],
  #[83,0,0,0,2,1,6,5,8],
  #[48,0,1,1,9,0,5,5,8],
  #[70,1,1,0,5,0,5,4,6],
  #[92,0,1,1,0,0,4,5,8],
  #[62,0,1,0,7,0,5,6,10],
  #[86,0,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_110 : Valid 12 110 (by decide) w110 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w115 : Array (Array ℕ) := #[#[156,0,0,0,0,0,1,6,12],
  #[66,0,1,0,0,6,6,6,10],
  #[85,1,0,0,1,2,6,5,8],
  #[52,0,1,0,10,0,5,6,10],
  #[82,0,0,1,0,3,6,5,8],
  #[47,0,1,0,11,0,5,6,10],
  #[79,1,0,0,0,4,6,4,6],
  #[97,0,1,1,0,0,4,5,8],
  #[68,1,0,0,7,0,5,6,10],
  #[93,1,1,0,0,1,6,5,8],
  #[63,1,0,0,8,0,5,6,10],
  #[89,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_115 : Valid 12 115 (by decide) w115 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w120 : Array (Array ℕ) := #[#[164,0,0,0,0,0,1,6,12],
  #[95,1,0,0,0,2,6,5,8],
  #[63,1,0,0,9,0,5,6,10],
  #[93,2,0,0,0,2,6,5,8],
  #[62,0,0,2,8,0,5,6,10],
  #[94,0,1,0,0,2,6,5,8],
  #[62,0,1,0,9,0,5,6,10],
  #[92,1,1,0,0,2,6,5,8],
  #[60,1,1,0,9,0,5,6,10],
  #[93,0,0,0,2,1,6,5,8],
  #[59,0,1,2,8,0,5,6,10],
  #[94,0,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 12 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w125 : Array (Array ℕ) := #[#[171,0,0,0,0,0,1,6,12],
  #[77,0,0,2,0,5,6,6,10],
  #[104,0,0,1,0,1,6,5,8],
  #[73,0,1,1,7,0,5,5,8],
  #[106,0,1,0,1,0,5,6,10],
  #[84,1,0,0,1,4,6,3,4],
  #[107,2,1,0,0,0,3,6,10],
  #[87,0,1,0,0,4,6,5,8],
  #[53,1,0,0,12,0,5,6,10],
  #[91,0,0,0,1,3,6,5,8],
  #[57,0,1,0,11,0,5,6,10],
  #[93,2,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_125 : Valid 12 125 (by decide) w125 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

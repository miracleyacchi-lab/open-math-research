import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w202 : Array (Array ℕ) := #[#[286,0,0,0,0,0,1,6,12],
  #[133,2,0,0,0,9,6,6,10],
  #[124,1,0,0,1,10,6,6,10],
  #[116,0,0,0,2,11,6,4,6],
  #[183,2,0,1,0,0,4,6,10],
  #[175,2,0,0,0,2,6,6,10],
  #[166,1,0,0,1,3,6,6,10],
  #[157,0,0,0,2,4,6,6,10],
  #[145,1,1,0,1,6,6,6,10],
  #[136,0,1,0,2,7,6,6,10],
  #[127,2,0,0,0,10,6,6,10],
  #[119,1,0,0,1,11,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_202 : Valid 12 202 (by decide) w202 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w217 : Array (Array ℕ) := #[#[309,0,0,0,0,0,1,6,12],
  #[193,1,0,0,1,1,6,6,10],
  #[186,0,1,0,1,2,6,6,10],
  #[182,0,0,0,0,4,6,6,10],
  #[172,2,0,0,0,5,6,6,10],
  #[165,1,1,0,0,6,6,6,10],
  #[160,0,0,1,0,7,6,6,10],
  #[151,0,1,0,2,7,6,6,10],
  #[147,0,0,0,1,9,6,6,10],
  #[138,0,0,2,0,10,6,6,10],
  #[130,1,1,0,1,11,6,6,10],
  #[127,1,0,0,0,13,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_217 : Valid 12 217 (by decide) w217 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w234 : Array (Array ℕ) := #[#[334,0,0,0,0,0,1,6,12],
  #[170,0,0,0,1,8,6,6,10],
  #[164,1,1,0,0,9,6,6,10],
  #[161,0,1,0,1,9,6,6,10],
  #[157,1,0,1,0,10,6,6,10],
  #[155,1,0,0,0,11,6,6,10],
  #[152,0,0,0,1,11,6,6,10],
  #[146,1,1,0,0,12,6,6,10],
  #[143,0,1,0,1,12,6,6,10],
  #[139,1,0,1,0,13,6,6,10],
  #[137,1,0,0,0,14,6,6,10],
  #[135,0,0,0,1,14,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_234 : Valid 12 234 (by decide) w234 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w253 : Array (Array ℕ) := #[#[363,0,0,0,0,0,1,1,2],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1],
  #[242,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_253 : Valid 12 253 (by decide) w253 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

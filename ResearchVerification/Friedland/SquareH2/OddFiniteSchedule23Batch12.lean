import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w136 : Array (Array ℕ) := #[#[189,0,0,0,0,0,1,6,12],
  #[104,0,0,1,0,3,6,5,8],
  #[80,0,1,2,7,0,5,5,8],
  #[65,0,1,1,11,0,5,4,6],
  #[114,0,0,3,0,0,4,5,8],
  #[98,0,0,2,4,0,5,5,8],
  #[82,0,0,1,8,0,5,5,8],
  #[67,0,0,0,12,0,5,5,8],
  #[114,0,1,1,1,0,5,5,8],
  #[98,0,1,0,5,0,5,5,8],
  #[81,1,0,1,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_136 : Valid 11 136 (by decide) w136 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w145 : Array (Array ℕ) := #[#[202,0,0,0,0,0,1,6,12],
  #[86,0,0,2,0,7,6,3,4],
  #[132,0,1,0,0,0,3,5,8],
  #[117,0,1,0,3,0,5,5,8],
  #[102,0,1,0,6,0,5,5,8],
  #[87,0,1,0,9,0,5,5,8],
  #[73,0,1,0,12,0,5,4,6],
  #[128,0,1,1,0,0,4,5,8],
  #[113,0,1,1,3,0,5,5,8],
  #[98,0,1,1,6,0,5,5,8],
  #[84,0,1,1,9,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_145 : Valid 11 145 (by decide) w145 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w154 : Array (Array ℕ) := #[#[216,0,0,0,0,0,1,6,12],
  #[125,0,1,1,0,2,6,5,8],
  #[108,0,1,2,5,0,5,5,8],
  #[97,1,0,0,9,0,5,5,8],
  #[83,1,0,1,11,0,5,5,8],
  #[72,0,1,0,14,0,5,5,8],
  #[135,0,0,1,1,0,5,5,8],
  #[121,0,0,2,3,0,5,5,8],
  #[107,0,0,3,5,0,5,5,8],
  #[94,1,1,0,9,0,5,5,8],
  #[85,0,0,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_154 : Valid 11 154 (by decide) w154 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w165 : Array (Array ℕ) := #[#[232,0,0,0,0,0,1,6,12],
  #[106,0,1,1,0,7,6,5,8],
  #[84,0,1,2,12,0,5,5,8],
  #[77,0,0,1,15,0,5,5,8],
  #[147,0,1,0,1,0,5,5,8],
  #[135,1,1,0,3,0,5,5,8],
  #[124,0,1,2,4,0,5,5,8],
  #[116,0,0,1,7,0,5,5,8],
  #[104,1,0,1,9,0,5,5,8],
  #[93,0,0,3,10,0,5,5,8],
  #[84,0,1,1,13,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_165 : Valid 11 165 (by decide) w165 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

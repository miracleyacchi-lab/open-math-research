import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w63 : Array (Array ℕ) := #[#[74,0,0,0,0,0,1,6,12],
  #[27,0,0,0,1,3,6,6,10],
  #[28,0,0,0,2,2,6,6,10],
  #[32,0,0,0,0,3,6,6,10],
  #[33,0,0,0,1,2,6,6,10],
  #[34,0,0,0,2,1,6,6,10],
  #[38,0,0,0,0,2,6,6,10],
  #[39,0,0,0,1,1,6,5,8],
  #[40,0,0,0,2,0,5,6,10],
  #[44,0,0,0,0,1,6,5,8],
  #[45,0,0,0,1,0,5,3,4],
  #[42,2,1,0,0,0,3,6,10],
  #[22,2,0,0,0,4,6,6,10],
  #[24,0,0,2,0,3,6,6,10],
  #[26,1,0,1,0,3,6,6,10],
  #[28,2,0,0,0,3,6,6,10],
  #[31,0,0,2,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_63 : Valid 17 63 (by decide) w63 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w64 : Array (Array ℕ) := #[#[76,0,0,0,0,0,1,5,10],
  #[41,0,0,0,2,0,5,4,6],
  #[43,0,0,2,0,0,4,3,4],
  #[45,1,1,0,0,0,3,6,10],
  #[23,1,1,0,1,3,6,6,10],
  #[29,0,0,1,0,3,6,6,10],
  #[31,0,1,0,1,2,6,6,10],
  #[35,0,0,0,2,1,6,6,10],
  #[37,0,0,2,0,1,6,6,10],
  #[40,1,1,0,0,1,6,5,8],
  #[44,1,0,0,1,0,5,3,4],
  #[47,0,1,0,0,0,3,6,10],
  #[25,0,1,0,1,3,6,6,10],
  #[29,0,0,0,2,2,6,6,10],
  #[31,0,0,2,0,2,6,6,10],
  #[34,1,1,0,0,2,6,6,10],
  #[39,1,0,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_64 : Valid 17 64 (by decide) w64 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w65 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,6,12],
  #[31,0,1,0,0,3,6,6,10],
  #[34,1,0,1,0,2,6,6,10],
  #[39,1,0,0,1,1,6,6,10],
  #[46,0,0,0,0,1,6,3,4],
  #[46,1,1,0,0,0,3,6,10],
  #[26,0,0,2,0,3,6,6,10],
  #[32,1,0,0,0,3,6,6,10],
  #[36,0,0,0,2,1,6,6,10],
  #[39,0,1,1,0,1,6,5,8],
  #[44,0,1,0,1,0,5,2,2],
  #[47,2,0,0,0,0,2,6,10],
  #[29,0,0,0,1,3,6,6,10],
  #[30,1,1,0,1,2,6,6,10],
  #[37,0,1,0,0,2,6,6,10],
  #[40,1,0,1,0,1,6,5,8],
  #[46,1,0,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_65 : Valid 17 65 (by decide) w65 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w66 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,5,10],
  #[45,0,1,0,1,0,5,1,1],
  #[52,0,0,0,0,0,1,6,10],
  #[29,1,0,1,0,3,6,6,10],
  #[34,0,1,1,0,2,6,6,10],
  #[40,1,0,0,1,1,6,5,8],
  #[45,0,1,0,1,0,5,1,1],
  #[52,0,0,0,0,0,1,6,10],
  #[29,1,0,1,0,3,6,6,10],
  #[34,0,1,1,0,2,6,6,10],
  #[40,1,0,0,1,1,6,5,8],
  #[45,0,1,0,1,0,5,1,1],
  #[52,0,0,0,0,0,1,6,10],
  #[29,1,0,1,0,3,6,6,10],
  #[34,0,1,1,0,2,6,6,10],
  #[40,1,0,0,1,1,6,5,8],
  #[45,0,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 17 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

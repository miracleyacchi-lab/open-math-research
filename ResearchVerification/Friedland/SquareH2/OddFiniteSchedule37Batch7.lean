import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w65 : Array (Array ℕ) := #[#[76,0,0,0,0,0,1,6,12],
  #[28,1,0,1,0,3,6,2,2],
  #[49,1,0,0,0,0,2,5,8],
  #[41,1,1,0,1,0,5,6,10],
  #[37,0,0,2,0,1,6,6,10],
  #[34,0,0,0,1,2,6,6,10],
  #[27,0,1,0,2,2,6,2,2],
  #[47,2,0,0,0,0,2,6,10],
  #[45,0,0,0,0,1,6,6,10],
  #[37,0,1,0,1,1,6,6,10],
  #[32,1,0,0,1,2,6,6,10],
  #[27,0,1,1,0,3,6,3,4],
  #[48,0,1,0,0,0,3,6,10],
  #[43,1,0,0,0,1,6,6,10],
  #[35,1,1,0,1,1,6,6,10],
  #[31,0,0,2,0,2,6,6,10],
  #[29,0,0,0,1,3,6,3,4],
  #[47,1,1,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_65 : Valid 18 65 (by decide) w65 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w66 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,6,12],
  #[46,0,0,0,0,1,6,6,10],
  #[41,0,0,0,1,1,6,6,10],
  #[36,0,0,0,2,1,6,6,10],
  #[34,0,0,0,0,3,6,6,10],
  #[30,0,0,0,1,3,6,1,1],
  #[52,0,0,0,0,0,1,5,8],
  #[47,0,0,0,1,0,5,5,8],
  #[42,0,0,0,2,0,5,6,10],
  #[40,0,0,0,0,2,6,6,10],
  #[35,0,0,0,1,2,6,6,10],
  #[30,0,0,0,2,2,6,6,10],
  #[29,0,0,0,0,4,6,3,4],
  #[45,2,1,0,0,0,3,6,10],
  #[46,0,0,0,0,1,6,6,10],
  #[41,0,0,0,1,1,6,6,10],
  #[36,0,0,0,2,1,6,6,10],
  #[36,0,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_66 : Valid 18 66 (by decide) w66 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w67 : Array (Array ℕ) := #[#[79,0,0,0,0,0,1,6,12],
  #[35,0,0,0,0,3,6,6,10],
  #[28,0,1,0,2,2,6,6,10],
  #[28,1,0,0,0,4,6,3,4],
  #[50,0,1,0,0,0,3,5,8],
  #[46,1,0,0,1,0,5,6,10],
  #[42,1,1,0,0,1,6,6,10],
  #[39,0,0,2,0,1,6,6,10],
  #[37,0,0,0,2,1,6,6,10],
  #[33,0,1,0,1,2,6,6,10],
  #[31,0,0,1,0,3,6,6,10],
  #[26,1,1,0,1,3,6,2,2],
  #[51,1,0,0,0,0,2,4,6],
  #[46,0,1,1,0,0,4,6,10],
  #[43,2,0,0,0,1,6,6,10],
  #[42,0,0,0,1,1,6,6,10],
  #[38,0,1,0,0,2,6,6,10],
  #[35,1,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 18 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w68 : Array (Array ℕ) := #[#[81,0,0,0,0,0,1,4,8],
  #[46,2,0,1,0,0,4,5,8],
  #[46,0,1,0,1,0,5,6,10],
  #[45,0,1,0,0,1,6,5,8],
  #[41,0,1,0,2,0,5,6,10],
  #[40,0,1,0,1,1,6,6,10],
  #[39,0,1,0,0,2,6,6,10],
  #[35,0,1,0,2,1,6,6,10],
  #[34,0,1,0,1,2,6,6,10],
  #[33,0,1,0,0,3,6,6,10],
  #[29,0,1,0,2,2,6,6,10],
  #[28,0,1,0,1,3,6,6,10],
  #[28,0,1,0,0,4,6,2,2],
  #[52,1,0,0,0,0,2,4,6],
  #[50,0,0,1,0,0,4,5,8],
  #[47,1,0,0,1,0,5,6,10],
  #[46,1,0,0,0,1,6,6,10],
  #[45,0,0,1,0,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_68 : Valid 18 68 (by decide) w68 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

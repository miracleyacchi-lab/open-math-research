import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w82 : Array (Array ℕ) := #[#[107,0,0,0,0,0,1,6,12],
  #[41,1,0,0,1,4,6,5,8],
  #[37,1,1,0,6,0,5,5,8],
  #[41,1,0,1,5,0,5,5,8],
  #[47,0,0,0,5,0,5,5,8],
  #[49,0,1,0,4,0,5,5,8],
  #[53,0,0,1,3,0,5,5,8],
  #[55,0,1,1,2,0,5,5,8],
  #[59,0,0,2,1,0,5,4,6],
  #[61,0,1,2,0,0,4,4,6],
  #[64,2,0,1,0,0,4,2,2],
  #[70,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 12 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w85 : Array (Array ℕ) := #[#[112,0,0,0,0,0,1,6,12],
  #[62,1,0,0,1,1,6,4,6],
  #[64,0,1,2,0,0,4,3,4],
  #[69,1,1,0,0,0,3,5,8],
  #[34,1,0,1,7,0,5,5,8],
  #[41,0,0,1,6,0,5,5,8],
  #[44,0,1,2,4,0,5,5,8],
  #[50,1,1,0,4,0,5,5,8],
  #[57,0,1,0,3,0,5,5,8],
  #[62,0,0,2,1,0,5,5,8],
  #[67,1,0,0,1,0,5,5,8],
  #[31,1,1,0,8,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_85 : Valid 12 85 (by decide) w85 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w88 : Array (Array ℕ) := #[#[116,0,0,0,0,0,1,6,12],
  #[50,0,0,0,2,3,6,5,8],
  #[53,0,0,0,5,0,5,5,8],
  #[57,0,1,2,2,0,5,5,8],
  #[68,0,0,0,2,0,5,3,4],
  #[70,2,1,0,0,0,3,5,8],
  #[37,1,0,1,7,0,5,5,8],
  #[45,0,0,2,5,0,5,5,8],
  #[52,1,0,1,4,0,5,5,8],
  #[60,0,0,2,2,0,5,5,8],
  #[67,1,0,1,1,0,5,2,2],
  #[74,2,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_88 : Valid 12 88 (by decide) w88 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w91 : Array (Array ℕ) := #[#[121,0,0,0,0,0,1,6,12],
  #[70,2,0,0,0,1,6,5,8],
  #[34,0,0,3,7,0,5,5,8],
  #[44,0,1,1,6,0,5,5,8],
  #[56,0,0,0,5,0,5,5,8],
  #[64,1,0,0,3,0,5,4,6],
  #[72,0,0,2,0,0,4,5,8],
  #[38,0,1,0,8,0,5,5,8],
  #[46,1,1,0,6,0,5,5,8],
  #[55,0,1,2,3,0,5,5,8],
  #[67,0,0,1,2,0,5,4,6],
  #[75,1,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_91 : Valid 12 91 (by decide) w91 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

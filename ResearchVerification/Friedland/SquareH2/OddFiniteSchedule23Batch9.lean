import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w76 : Array (Array ℕ) := #[#[100,0,0,0,0,0,1,4,8],
  #[58,0,0,2,0,0,4,5,8],
  #[32,0,0,0,7,0,5,5,8],
  #[39,0,1,0,5,0,5,5,8],
  #[48,0,0,1,3,0,5,5,8],
  #[55,0,1,1,1,0,5,2,2],
  #[62,2,0,0,0,0,2,5,8],
  #[37,0,0,0,6,0,5,5,8],
  #[44,0,1,0,4,0,5,5,8],
  #[53,0,0,1,2,0,5,4,6],
  #[60,0,1,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_76 : Valid 11 76 (by decide) w76 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w79 : Array (Array ℕ) := #[#[104,0,0,0,0,0,1,6,12],
  #[48,2,0,0,0,3,6,5,8],
  #[56,0,0,1,2,0,5,3,4],
  #[62,2,1,0,0,0,3,5,8],
  #[37,0,0,2,5,0,5,5,8],
  #[48,1,0,0,4,0,5,5,8],
  #[59,0,0,0,2,0,5,5,8],
  #[29,1,0,1,7,0,5,5,8],
  #[41,0,0,1,5,0,5,5,8],
  #[49,0,1,2,2,0,5,5,8],
  #[60,1,1,0,1,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_79 : Valid 11 79 (by decide) w79 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w82 : Array (Array ℕ) := #[#[109,0,0,0,0,0,1,3,6],
  #[69,0,1,0,0,0,3,5,8],
  #[41,0,1,1,5,0,5,5,8],
  #[53,1,1,0,3,0,5,4,6],
  #[65,0,1,1,0,0,4,5,8],
  #[37,0,1,2,5,0,5,5,8],
  #[53,0,0,0,4,0,5,4,6],
  #[61,0,1,2,0,0,4,5,8],
  #[36,1,0,0,7,0,5,5,8],
  #[49,0,0,1,4,0,5,5,8],
  #[61,1,0,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_82 : Valid 11 82 (by decide) w82 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w87 : Array (Array ℕ) := #[#[116,0,0,0,0,0,1,6,12],
  #[59,0,1,0,2,1,6,4,6],
  #[73,0,0,1,0,0,4,5,8],
  #[48,0,0,0,6,0,5,5,8],
  #[60,0,0,3,1,0,5,5,8],
  #[35,0,0,2,7,0,5,5,8],
  #[53,0,0,0,5,0,5,4,6],
  #[65,0,0,3,0,0,4,5,8],
  #[40,0,0,2,6,0,5,5,8],
  #[58,0,0,0,4,0,5,4,6],
  #[70,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_87 : Valid 11 87 (by decide) w87 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23
